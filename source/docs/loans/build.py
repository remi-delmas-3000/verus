#!/usr/bin/env python3
"""Render README.md with Pandoc. Pass --pdf to also print with WeasyPrint."""
import argparse
from pathlib import Path
import re
import subprocess
from urllib.parse import urljoin

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "book"
SOURCE = "https://github.com/remi-delmas-3000/verus/blob/loan-checker-fnptr-wip/source/docs/loans/"

STYLE = """
body{margin:3em auto;max-width:46em;padding:0 1.25em;font:18px/1.5 Georgia,serif;color:#182e42}
h1,h2,h3,table,nav,header{font-family:Helvetica,Arial,sans-serif}
header{color:#006b62;font-size:.73em;letter-spacing:.12em;font-weight:bold;border-bottom:2px solid;padding-bottom:.7em}
h1{font-size:2.1em;line-height:1.1;letter-spacing:-.03em;margin:.55em 0}
h2{color:#006b62;font-size:1.55em;line-height:1.15;margin:1.35em 0 .65em}
h3{font-size:1.1em;margin:1.3em 0 .55em}
a{color:#006b62;text-underline-offset:.15em}
nav{font-size:.86em;padding:1em;background:#edf6f4}
summary{cursor:pointer;font-weight:bold}
nav div{columns:2 20em;margin-top:.6em}
nav a{break-inside:avoid;display:block;padding:.16em}
table{border-collapse:collapse;font-size:.86em;line-height:1.34;width:100%}
td,th{padding:.56em;text-align:left;vertical-align:top;border-bottom:1px solid #bfcdd0}
th{background:#173649;color:white}
td:first-child{font-weight:bold;width:21%}
tr:nth-child(even){background:#f1f6f6}
pre{background:#eef4f6;padding:1em;white-space:pre-wrap;border-left:3px solid #00796f}
code{font: .89em 'Menlo',monospace;overflow-wrap:anywhere}
li{margin:.45em 0}
@page{size:A4;margin:20mm 20mm 19mm;
 @top-left{content:'VERUS    /    DEMONIC LOAN MONITORING';font:bold 8pt Arial;color:#006b62}
 @bottom-right{content:counter(page) '   /   ' counter(pages);font:9pt Arial;color:#456}}
@media print{
 body{margin:0;padding:0;font-size:11pt;line-height:1.34;max-width:none}
 p{margin:.75em 0} h3{margin:1em 0 .45em} td,th{padding:.48em}
 header,nav{display:none}
 pre{font-size: .91em}
 h2:not(#priorities){break-before:page;margin-top:0}
 h1,h2,h3{break-after:avoid}
 pre,tr{break-inside:avoid}
 a{text-decoration:none}
 *{print-color-adjust:exact}
}
"""


def render(base):
    body = subprocess.check_output(
        ["pandoc", "-f", "gfm", "-t", "html", "--wrap=none", "--syntax-highlighting=none", ROOT / "README.md"],
        text=True,
    )

    def link(m):
        target = m[1]
        if not target.startswith(("https:", "http:", "#")):
            target = urljoin(base, target) if base else "../" + target
        return f'href="{target}"'

    body = re.sub(r'href="([^"]+)"', link, body)
    nav = "".join(f'<a href="#{slug}">{title}</a>'
                  for slug, title in re.findall(r'<h2 id="([^"]+)">([^<]+)</h2>', body))
    body = body.replace("</h1>", f"</h1><nav><details><summary>Contents</summary><div>{nav}</div></details></nav>", 1)
    return f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Demonic loan monitoring in Verus</title><style>{STYLE}</style>
<body><header>VERUS &nbsp; / &nbsp; DEMONIC LOAN MONITORING</header>{body}</body></html>"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true")
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    (OUT / "index.html").write_text(render(None), encoding="utf-8")
    if args.pdf:
        from weasyprint import HTML
        HTML(string=render(SOURCE)).write_pdf(OUT / "loans.pdf")


if __name__ == "__main__":
    main()
