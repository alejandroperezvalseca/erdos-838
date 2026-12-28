#!/usr/bin/env python3
"""Build paper/erdos-hammer-838.pdf from article.md with Pandoc and Typst.

    pip install -r paper/requirements.txt
    python3 paper/build.py
"""
import json
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path

import pypandoc
import typst
from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
TARGET = HERE / 'erdos-hammer-838.pdf'
# Date of publication. It is also written once in article.md, in Section 1.2.
DATE = '28 December 2026'
# Mathematics, code and existing links are never searched for cross-references.
OPAQUE = re.compile(r'(\$[^$]*\$|```.*?```|`[^`]*`|#link\("[^"]*"\)|\\\[(?!\d)|^#eqn\("[^"]*"\)|^[=<].*?$)', re.S | re.M)


def pandoc(text):
    p = subprocess.run(
        [pypandoc.get_pandoc_path(), '-f', 'markdown+tex_math_single_backslash-smart', '-t', 'typst', '--wrap=none'],
        input=text, text=True, capture_output=True, check=True)
    if p.stderr:
        raise RuntimeError(p.stderr)
    return p.stdout


def cross_references(text, equations):
    """Link citations, equations, sections and statements in the running text."""
    def cite(m):
        numbers = ', '.join(f'#link(<ref-{n}>)[{n}]' for n in m[1].split(', '))
        return r'#text(style: "normal")[\[' + numbers + re.sub(r'(p\.|Sections?|Theorem) (?=[\d(])', r'\1~', m[2] or '') + r'\]]'

    def plain(t):
        out = []
        t = t.replace("\\'", '’')
        # A citation may contain section or equation numbers of the cited work.
        for piece in re.split(r'(\\\[\d(?:, \d)*(?:, [^\]]*?)?\\\])', t):
            if piece.startswith(r'\['):
                out.append(re.sub(r'\\\[(\d(?:, \d)*)(, .*?)?\\\]', cite, piece, flags=re.S))
                continue
            piece = re.sub(r'\((\d{1,2})\)', lambda m: f'(#link(<eq-{m[1]}>)[{m[1]}])' if m[1] in equations else m[0], piece)
            piece = re.sub(r'\b(Section) (\d+)(?:\.(\d))?(?![\d.]*\d)', lambda m: f'#link(<sec-{m[2]}' + (f'-{m[3]}' if m[3] else '') + f'>)[{m[1]}~{m[2]}' + (f'.{m[3]}' if m[3] else '') + ']', piece)
            piece = re.sub(r'\b(Theorem|Lemma) (\d)\b', lambda m: f'#link(<{m[1].lower()}-{m[2]}>)[{m[1]}~{m[2]}]', piece)
            piece = re.sub(r'\b(Theorems|Sections) (\d(?:\.\d)?) and (\d(?:\.\d)?)\b', lambda m: '{0} #link(<{1}-{2}>)[{3}] and #link(<{1}-{4}>)[{5}]'.format(
                m[1], {'Theorems': 'theorem', 'Sections': 'sec'}[m[1]], m[2].replace('.', '-'), m[2], m[3].replace('.', '-'), m[3]), piece)
            out.append(piece)
        return ''.join(out)

    pieces = OPAQUE.split(text)
    return ''.join(p if i % 2 else plain(p) for i, p in enumerate(pieces))


def convert(text):
    text, references = text.split('## References')
    tags = []

    def untag(m):
        tag = re.search(r'\\tag\{(\d+)\}', m[1])
        tags.append(tag[1] if tag else '')
        return r'\[' + re.sub(r'\s*\\tag\{\d+\}', '', m[1]).strip() + r'\]'

    text = re.sub(r'\\\[(.*?)\\\]', untag, text, flags=re.S)
    text = re.sub(r'<!-- statement: (\w+) (\d) -->\s*', r'\n\nBEGINSTATEMENT\1X\2\n\n', text)
    text = re.sub(r'\s*<!-- end -->', '\n\nENDSTATEMENT\n', text)
    body = pandoc(text)
    body = re.sub(r'^<[^>\n]+>\n', '', body, flags=re.M)
    body = re.sub(r'^=(=+ )', r'\1', body, flags=re.M)
    # Section labels from the printed numbers.
    body = re.sub(r'^(=+ (\d+)(?:\.(\d+))?\. .*)$', lambda m: f'{m[1]} <sec-{m[2]}' + (f'-{m[3]}' if m[3] else '') + '>', body, flags=re.M)
    count = iter(tags)

    def display(m):
        if not (m[1].startswith(' ') and m[1].endswith(' ')):
            return m[0]
        return f'\n#eqn("{next(count)}")[${m[1]}$]\n'

    body = re.sub(r'\$([^$]*)\$', display, body)
    if next(count, None) is not None:
        raise RuntimeError('displayed equations were lost')
    body = cross_references(body, set(filter(None, tags)))
    body = re.sub(r'BEGINSTATEMENT(\w+)X(\d)\n', lambda m: f'#statement("{m[1]} {m[2]}", "{m[1].lower()}-{m[2]}")[', body)
    body = body.replace('ENDSTATEMENT', ']')
    body = body.replace('table.hline(),', 'table.hline(stroke: 0.4pt),').replace('[16], [8], [2288], [17099],', '[16], [8], [2288], [17099], table.hline(stroke: 0.7pt),')
    body = body.replace('table.header(', 'table.hline(stroke: 0.7pt), table.header(')
    body = body.replace(' $square.stroked.tiny$', '#proof-end')
    body = body.replace('FIGURE1', '#figure(include("figure1.typ"), placement: auto, caption: [Two lists for $r=2$. The first masks disagree at position 5, '
                        'where the shorter symbol ends. The expansion of the longer symbol already has two extra ones. Both paths finish at the same height. '
                        'The vertical axis gives the cumulative number of ones, the horizontal axis the position in the expansion.]) <figure-1>')
    body = body.replace('Figure 1 shows', '#link(<figure-1>)[Figure~1] shows')
    items = [line[2:] for line in pandoc(references).splitlines() if line.startswith('+ ')]
    entries = '\n'.join(f'#reference("{i}")[{item}]' for i, item in enumerate(items, 1))
    return body + '\n= References\n' + entries + '\n'


def main():
    read = lambda name: (HERE / name).read_text(encoding='utf-8')
    source = HERE / 'build.typ'
    article = read('article.md')
    if f'As far as we know on {DATE}' not in article:
        raise SystemExit(f'Section 1.2 of article.md does not carry the date {DATE}')
    source.write_text('\n'.join([read('style.typ'), read('opening.typ').replace('PUBLICATION-DATE', DATE), convert(article)]), encoding='utf-8')
    timestamp = int(datetime.strptime(DATE, '%d %B %Y').replace(tzinfo=timezone.utc).timestamp())
    data, warnings = typst.compile_with_warnings(str(source), root=str(HERE), timestamp=timestamp, ignore_system_fonts=True)
    for w in warnings:
        print('warning:', getattr(w, 'diagnostic', w))
    TARGET.write_bytes(data)
    wide = json.loads(typst.query(str(source), '<overflow>', field='value', root=str(HERE), ignore_system_fonts=True))
    source.unlink()
    if wide:
        raise SystemExit('Equations wider than the text: ' + '; '.join(wide))
    print(TARGET.name, len(PdfReader(TARGET).pages), 'pages', len(data), 'bytes')


if __name__ == '__main__':
    main()
