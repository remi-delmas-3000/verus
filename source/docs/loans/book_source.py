"""Read the mdBook outline and the line-based inclusions used by both editions."""
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "src"
INCLUDE = re.compile(r"^\{\{#include ([^:}]+)(?::(\d+):(\d*))?\}\}$", re.MULTILINE)


@dataclass
class Chapter:
    path: Path
    part: str
    number: str
    title: str
    content: str

    @property
    def key(self):
        return self.path.relative_to(SOURCE).with_suffix("").as_posix()

    @property
    def ident(self):
        return self.key.replace("/", "-")


def expand(path):
    """Resolve 1-based, inclusive mdBook ranges. Never silently truncate an excerpt."""
    chunks = []

    def excerpt(match):
        file, start, stop = match.groups()
        source = (path.parent / file).resolve()
        lines = source.read_text(encoding="utf-8").splitlines()
        lo, hi = int(start or 1), int(stop or len(lines))
        if not 1 <= lo <= hi <= len(lines):
            raise ValueError(f"{path}: bad line range {match[0]}")
        chunks.append((source, lo, hi))
        return "\n".join(lines[lo - 1:hi])

    result = INCLUDE.sub(excerpt, path.read_text(encoding="utf-8"))
    if "{{#include" in result:
        raise ValueError(f"Unrecognized include in {path}")
    # Readers should be able to reconstruct the actual checked files in order.
    if path.parent.name == "appendix" and chunks:
        file, next_line = chunks[0][0], 1
        for source, lo, hi in chunks:
            if file != source or next_line != lo:
                raise ValueError(f"{path}: unexpected excerpt at {source}:{lo}")
            next_line = hi + 1
        if next_line != 1 + len(file.read_text(encoding="utf-8").splitlines()):
            raise ValueError(f"{path} omits the end of {file}")
    return result


def outline():
    chapters = []
    part, number, appendix = "", 0, 0
    for line in (SOURCE / "SUMMARY.md").read_text(encoding="utf-8").splitlines():
        if not line or line == "# Summary":
            continue
        if line.startswith("# "):
            part = line[2:]
            continue
        if line == "---":
            part = "Reference"
            continue
        link = re.fullmatch(r"(- )?\[([^]]+)\]\(([^)]+\.md)\)", line)
        if not link:
            raise ValueError(f"Unrecognized outline entry {line!r}")
        if link[1]:
            number += 1
            label = str(number)
        elif part == "Reference":
            label = chr(ord("A") + appendix)
            appendix += 1
        else:
            label = ""
        path = SOURCE / link[3]
        chapters.append(Chapter(path, part, label, link[2], expand(path)))
    paths = {c.path for c in chapters}
    extra = set(SOURCE.rglob("*.md")) - paths - {SOURCE / "SUMMARY.md"}
    if extra or len(paths) != len(chapters):
        raise ValueError(f"Check SUMMARY.md for missing {extra} or duplicate chapters")
    return chapters
