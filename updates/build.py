"""Build the PDF offline. From this directory, install the pinned packages first.

    python3 -m pip install -r requirements.txt
    python3 -B build.py
"""
from pathlib import Path
import json
import re
import subprocess
from datetime import datetime, timezone

import pypandoc
from pypdf import PdfReader
import typst

HERE = Path(__file__).resolve().parent


def pandoc(text):
    p = subprocess.run(
        [pypandoc.get_pandoc_path(), '-f', 'markdown+tex_math_single_backslash-smart-citations',
         '-t', 'typst', '--wrap=none'], input=text, capture_output=True, text=True, check=True)
    if p.stderr:
        raise RuntimeError(p.stderr)
    return p.stdout.strip()


def convert(text):
    heading, author, subtitle, text = text.split('\n\n', 3)
    title = heading.removeprefix('# ')
    header = f"""#set document(title: {json.dumps(title,ensure_ascii=False)}, author: {json.dumps(author)})
#align(center)[
  #set par(justify: false, first-line-indent: 0pt)
  #text(size: 16.5pt, weight: "bold", hyphenate: false)[{title.replace(' in Erdős', chr(92)+' in Erdős')}]
  #v(3pt)
  #text(size: 11.5pt)[{author}]
  #v(2pt)
  #text(size: 10pt, style: "italic")[{subtitle}]
]
#v(4pt)
"""
    text, refs = text.split('## References')
    body = re.sub(r'^<[^>\n]+>$', '', pandoc(text), flags=re.M)
    body = re.sub(r'\\\[(SB|S|H)(, .*?)?\\\]', r'#link(<ref-\1>)[\\[\1\2\\]]', body)
    body = re.sub(r"(`updates/[a-z.]+`)", r"#box[\1]", body)
    body = re.sub(r"\$c = lim_.*?\$", lambda m: "#box[" + m[0] + "]", body)
    body = re.sub(r"^== ([245]\. )", r"#pagebreak(weak: true)\n== \1", body, flags=re.M)
    body = re.sub(r'^(\x60[0-9a-f]{64}\x60)$', r'#align(center)[\1]', body, flags=re.M)
    body = re.sub(r'columns: \([0-9.]+%, [0-9.]+%, [0-9.]+%\),', 'columns: (auto, auto, auto),', body)
    entries = []
    for line in refs.strip().split('\n\n'):
        key, item = line.split('] ', 1)
        entries.append(f'#entry("{key[1:]}")[{pandoc(item)}]')
    return header + body + '\n\n== References\n' + '\n'.join(entries) + '\n'


def main():
    source = (HERE / 'article.md').read_text(encoding='utf-8')
    content = (HERE / 'style.typ').read_text(encoding='utf-8') + '\n' + convert(source)
    stamp = int(datetime(2026, 12, 29, tzinfo=timezone.utc).timestamp())
    try:
        data, warnings = typst.compile_with_warnings(content.encode(), root=str(HERE),
                                                     timestamp=stamp, ignore_system_fonts=True)
    except typst.TypstError as exc:
        raise RuntimeError(exc.diagnostic) from exc
    if warnings:
        raise RuntimeError([w.diagnostic for w in warnings])
    path = HERE / 'updates.pdf'
    path.write_bytes(data)
    pdf = PdfReader(path)
    print(path.name, len(pdf.pages), 'pages', len(data), 'bytes')


if __name__ == '__main__':
    main()
