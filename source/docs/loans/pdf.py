#!/usr/bin/env python3
"""Generate an editable, self-contained XeLaTeX manuscript and its PDF."""
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import textwrap
from pathlib import Path
from urllib.parse import unquote, urldefrag

from book_source import ROOT, SOURCE, outline

NAME = "demonic-loan-monitoring"
BRIEF = "dlm-fpc-brief"
OUTPUT = ROOT / "print"
TEMPLATE = ROOT / "latex" / "template.tex"
ESCAPES = {s: "\\" + s for s in "#$%&_{}"}
ESCAPES.update({"\\": r"\textbackslash{}", "^": r"\textasciicircum{}",
                "~": r"\textasciitilde{}"})
# Widths in reading order, as percentages of the space left after gutters.
# Unspecified tables use the general proportions for their column count.
STANDARD = {2: (37, 63), 3: (28, 32, 40), 4: (24, 25, 25, 26), 5: (23, 18, 19, 20, 20)}
WIDTHS = {
    "introduction": [(33, 67)], "glossary": [(24, 76), (40, 25, 35), (24, 76)],
    "tags": [(28, 24, 24, 24), (18, 19, 20, 21, 22), (46, 27, 27)],
    "two-phase": [(26, 34, 40), (43, 27, 30)],
    "protectors": [(23, 16, 19, 20, 22), (22, 78), (49, 51)],
    "traces": [(24, 19, 19, 38), (28, 34, 38)], "loan": [(42, 24, 34)],
    "release": [(40, 29, 31)], "simulation": [(18, 18, 18, 18, 28)],
    "agreement": [(43, 57), (30, 35, 35)], "reduction": [(24, 22, 54)],
    "reflection": [(21, 19, 60)], "effects": [(19, 26, 29, 26)],
    "refinement": [(16, 23, 15, 46)], "boundaries": [(15, 36, 49)],
    "coercion": [(21, 22, 22, 35)], "case-study": [(20, 38, 42), (33, 29, 38)],
    "compiler": [(18, 37, 45)], "evaluation": [(37, 11, 52), (33, 67), (31, 23, 46)],
    "reproduce": [(10, 33, 57)], "sources": [(39, 61)],
}


def tex(value):
    return "".join(ESCAPES.get(c, c) for c in value)


def code(value):
    # Give long identifiers and paths legal, non-printing breakpoints.
    return r"\C{" + r"\allowbreak{}".join(
        tex(x) for x in re.split(r"(?<=[/._-])", value)) + "}"


def as_ast(chapter):
    result = subprocess.run(["pandoc", "-f", "commonmark_x-smart", "-t", "json"],
                            input=chapter.content, capture_output=True, text=True, check=True)
    return json.loads(result.stdout)["blocks"]


class Renderer:
    def __init__(self):
        self.targets = set()
        self.links = set()

    def inlines(self, nodes):
        return "".join(self.inline(node) for node in nodes)

    def inline(self, node):
        kind, body = node["t"], node.get("c")
        if kind == "Str":
            return tex(body)
        if kind in ("Space", "SoftBreak"):
            return " "
        if kind == "Code":
            return code(body[1])
        if kind in ("Strong", "Emph"):
            macro = r"\textbf" if kind == "Strong" else r"\emph"
            return macro + "{" + self.inlines(body) + "}"
        if kind == "Link":
            text = self.inlines(body[1])
            url = body[2][0]
            if url.startswith(("http://", "https://")):
                return r"\href{" + url + "}{" + text + "}"
            path, anchor = urldefrag(unquote(url))
            file = (self.chapter.path.parent / path).resolve() if path else self.chapter.path
            dest = file.relative_to(SOURCE).with_suffix("").as_posix().replace("/", "-")
            if anchor:
                dest += ":" + anchor
            self.links.add(dest)
            return r"\hyperlink{" + dest + "}{" + text + "}"
        raise ValueError(f"Unrendered inline in {self.chapter.path}: {node}")

    def table(self, fields):
        _, caption, columns, head, bodies, foot = fields
        if caption[1] or foot[1] or len(bodies) != 1 or len(head[1]) != 1:
            raise ValueError(f"Unsupported table in {self.chapter.key}")
        widths = WIDTHS.get(self.chapter.path.stem, [])
        sizes = widths[self.table_index] if len(widths) > self.table_index else STANDARD[len(columns)]
        self.table_index += 1
        if len(sizes) != len(columns) or sum(sizes) != 100:
            raise ValueError(f"Check column widths in {self.chapter.key}")
        # Keep the sum at exactly linewidth, including both sides of every gutter.
        spec = "".join(r"P{\dimexpr " + f"{n/100:.2f}" + r"\linewidth-" +
                       f"{(len(sizes)-1)*10*n/100:.2f}" + r"pt\relax}" for n in sizes)

        def row(cells, header=False):
            items = []
            for cell in cells[1]:
                content = self.blocks(cell[4])
                items.append(r"\TableHeading{" + content + "}" if header else content)
            return " & ".join(items) + r" \\"

        return "\n".join([
            r"\begin{BookTable}", r"\noindent\begin{tabular}{@{}" + spec + "@{}}",
            r"\toprule", row(head[1][0], True), r"\midrule",
            "\n\\addlinespace[2pt]\n".join(row(r) for r in bodies[0][3]),
            r"\bottomrule", r"\end{tabular}", r"\end{BookTable}",
        ])

    def block(self, item):
        kind, body = item["t"], item.get("c")
        if kind in ("Plain", "Para"):
            s = self.inlines(body)
            return textwrap.fill(s, width=102, break_long_words=False, break_on_hyphens=False)
        if kind == "Table":
            return self.table(body)
        if kind == "Header":
            level, attr, nodes = body
            anchor = self.chapter.ident + ":" + attr[0]
            self.targets.add(anchor)
            size = 14 if level == 2 else 12
            return (r"\BookSection{" + anchor + "}{" + str(self.depth + level - 1) +
                    "}{" + self.inlines(nodes) + "}{" + str(size) + "}")
        if kind == "CodeBlock":
            attr, contents = body
            lang = attr[1][0] if attr[1] else "text"
            if self.chapter.key.startswith("appendix/") and lang == "lean":
                start = self.line
                self.line += contents.count("\n") + 1
                return (r"\begin{LeanSource}[firstnumber=" + str(start) + "]\n" +
                        contents + "\n" + r"\end{LeanSource}")
            lines = contents.count("\n") + 1
            space = min(lines + 1, 6 if lines > 20 else 18)
            return (f"% {lang}\n\\Needspace{{{space}\\baselineskip}}\n" +
                    "\\begin{Listing}\n" + contents + "\n\\end{Listing}")
        if kind in ("OrderedList", "BulletList"):
            env = "enumerate" if kind == "OrderedList" else "itemize"
            rows = body[1] if kind == "OrderedList" else body
            return (r"\begin{" + env + "}\n" +
                    "\n".join(r"\item " + self.blocks(row) for row in rows) +
                    "\n\\end{" + env + "}")
        if kind == "RawBlock" and body[0] == "html" and 'class="loan-demo"' in body[1]:
            return ""  # The static trace follows the interactive controls.
        raise ValueError(f"Unrendered block in {self.chapter.path}: {item}")

    def blocks(self, items):
        return "\n\n".join(filter(None, map(self.block, items)))

    def render(self):
        toc = [r"\ContentsHead{Parts I–III}"]
        pages, part, sources = [], "", False
        for ch in outline():
            self.chapter, self.table_index, self.line = ch, 0, 1
            self.depth = 1 if ch.part else 0
            self.targets.add(ch.ident)
            if ch.part != part:
                part = ch.part
                if part.startswith("IV. "):
                    toc.append(r"\clearpage\ContentsHead{Parts IV–VI and reference}")
                toc.append(r"\ContentsPart{" + tex(part) + "}")
                pages.append(r"\clearpage\bookmark[dest=" + ch.ident +
                             ",level=0]{" + tex(part) + "}")
            has_source = ch.key.startswith("appendix/") and "```lean" in ch.content
            if has_source != sources:
                pages.append(r"\SourcePages" if has_source else r"\ProsePages")
                sources = has_source
            title = tex(ch.title)
            label = ch.number
            toc.append(r"\ContentsLine{" + ch.ident + "}{" + label + "}{" + title + "}")
            if label.isdigit():
                eyebrow = "Part " + tex(part.replace(". ", " · ")) + r"\quad / \quad Chapter " + label
            else:
                eyebrow = "Appendix " + label if label else "Introduction"
            mark = tex(part) if part else "Introduction"
            nav = label + ". " + title if label else title
            args = [mark, title, ch.ident, str(self.depth), nav, eyebrow]
            pages.append("% " + ch.key + ".md\n" + r"\BookChapter{" + "}{".join(args) + "}")
            blocks = as_ast(ch)
            if blocks[0]["t"] != "Header" or blocks[0]["c"][0] != 1:
                raise ValueError(f"Missing chapter heading in {ch.key}")
            pages.append(self.blocks(blocks[1:]))
        if self.links - self.targets:
            raise ValueError(f"Unknown LaTeX destinations: {self.links - self.targets}")
        return (TEMPLATE.read_text(encoding="utf-8")
                .replace("%<contents>", "\n".join(toc))
                .replace("%<chapters>", "\n\n".join(pages)))


def compile_pdf(manuscript):
    name = manuscript.stem
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        env = dict(os.environ, TEXMFVAR=str(temp / "texmf"), XDG_CACHE_HOME=str(temp / "cache"))
        shutil.copyfile(manuscript, temp / manuscript.name)
        for run in range(1, 5):
            print(f"XeLaTeX pass {run}", flush=True)
            args = ["xelatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                    "-file-line-error", manuscript.name]
            result = subprocess.run(args, cwd=temp, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = (temp / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            (OUTPUT / (name + ".log")).write_text(log, encoding="utf-8")
            if result.returncode:
                raise SystemExit("\n".join(result.stdout.splitlines()[-30:]))
            if run > 1 and not re.search("Rerun to get|Rerun LaTeX|undefined references", log):
                break
        else:
            raise SystemExit("Cross-references failed to converge")
        issues = [line for line in log.splitlines() if re.search(
            r"Missing character|Overfull \\[hv]box|multiply defined|undefined references", line)]
        if issues:
            raise SystemExit("Check the XeLaTeX log in print/\n" + "\n".join(issues[:20]))
        if name == BRIEF and not re.search(r"\(10 pages?\)", log):
            raise SystemExit("The brief must fit on its ten designed pages. Check print/ for the log.")
        pdf = OUTPUT / (name + ".pdf")
        shutil.copyfile(temp / pdf.name, pdf)
        print(pdf)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true", help="only generate the manuscript")
    parser.add_argument("--brief", action="store_true", help="build the ten-page design note")
    args = parser.parse_args()
    OUTPUT.mkdir(exist_ok=True)
    file = OUTPUT / ((BRIEF if args.brief else NAME) + ".tex")
    if args.brief:
        shutil.copyfile(TEMPLATE.with_name(file.name), file)
    else:
        file.write_text(Renderer().render(), encoding="utf-8")
    print(file, flush=True)
    if not args.tex_only:
        compile_pdf(file)
