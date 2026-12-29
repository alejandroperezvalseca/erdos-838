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


def untag(text):
    """Remove the equation numbers, which Pandoc drops, and return them in order."""
    tags = []

    def one(m):
        tag = re.search(r'\\tag\{(\d+)\}', m[1])
        tags.append(tag[1] if tag else '')
        return '\\[' + re.sub(r'\s*\\tag\{\d+\}', '', m[1]) + '\\]'

    return re.sub(r'\\\[(.*?)\\\]', one, text, flags=re.S), tags


def number(body, tags):
    """Number the displayed equations and link the references to them."""
    left = iter(tags)

    def display(m):
        if not (m[1].startswith(' ') and m[1].endswith(' ')):
            return m[0]
        tag = next(left)
        if not tag:
            return m[0]
        return f'#math.equation(block: true, numbering: _ => "({tag})", ${m[1]}$) <eq-{tag}>'

    body = re.sub(r'\$([^$]*)\$', display, body)
    if next(left, None) is not None:
        raise RuntimeError('displayed equations were lost')
    # Leave citations such as [SB, (33)], mathematics and code as they are.
    skip = r'\\\[(?:SB|S|U|P|H)\b.*?\\\]|\$[^$]*\$|`[^`]*`|"\(\d+\)"'
    return re.sub(skip + r'|\((\d+)\)', lambda m: m[0] if m[1] is None
                  else f'(#link(<eq-{m[1]}>)[{m[1]}])', body)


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
    text, tags = untag(text)
    body = re.sub(r'^<[^>\n]+>$', '', pandoc(text), flags=re.M)
    body = number(body, tags)
    body = body.replace(' $square.stroked.tiny$', '#proof-end')
    body = re.sub(r'\\\[(SB|S|U|P|H)(, .*?)?\\\]', r'#link(<ref-\1>)[\\[\1\2\\]]', body)
    body = re.sub(r"(`(?:logarithm|profiles)/[a-zA-Z0-9./]+`)", r"#box[\1]", body)
    body = re.sub(r"\$c = lim_.*?\$", lambda m: "#box[" + m[0] + "]", body)
    body = re.sub(r'^(\x60[0-9a-f]{64}\x60)$', r'#align(center)[\1]', body, flags=re.M)
    body = re.sub(r'columns: \(([\d.%, ]+)\)',
                  lambda m: 'columns: (' + 'auto, ' * m[1].count('%') + ')', body)
    # Separate the groups of columns in the two long tables.
    for n, group in ((9, 3), (8, 4)):
        columns = 'columns: (' + 'auto, ' * n + '),'
        if body.count(columns) != 1:
            raise RuntimeError('table columns')
        gaps = ', '.join('16pt' if i % group == 0 else '0pt' for i in range(1, n))
        body = body.replace(columns, columns + f' column-gutter: ({gaps}),')
    # Keep the statement of Proposition 3 on one page.
    body = re.sub(r"^(== 3\. )", r"#pagebreak(weak: true)\n\1", body, flags=re.M)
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
    path = HERE / 'logarithm.pdf'
    path.write_bytes(data)
    pdf = PdfReader(path)
    print(path.name, len(pdf.pages), 'pages', len(data), 'bytes')


if __name__ == '__main__':
    main()
