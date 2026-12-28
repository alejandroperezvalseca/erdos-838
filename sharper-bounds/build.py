#!/usr/bin/env python3
"""Build sharper-bounds.pdf from article.md with Pandoc and Typst.

    pip install -r paper/requirements.txt
    python3 sharper-bounds/build.py
"""
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

import pypandoc
import typst
from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
TARGET = HERE / 'sharper-bounds.pdf'
# Date of publication.
DATE = '28 December 2026'
# Mathematics, code and existing links are never searched for cross-references.
OPAQUE = re.compile(r'(\$[^$]*\$|```.*?```|`[^`]*`|#link\("[^"]*"\)|\\\[(?!\d)|#eqn\("[^"]*"\)|^[=<].*?$|\bits (?:Theorem|Lemma) \d(?:, Proposition \d, Lemma \d)?|proof of Theorem 5)', re.S | re.M)


# Line breaks that only the page width needs. Each text must occur once in article.md.
BREAKS = [
    (r""" \sum_v \pi(v)h(v)W(j(v)\delta)
       \le (c+3\delta)M + O_{\delta,W}\big(M[h_2(2^{-\kappa})+2^{-\kappa}]\big)
                    +o_{\delta,\kappa,W}(M). """,
     r""" \begin{aligned}\sum_v \pi(v)h(v)W(j(v)\delta)
       \le{}& (c+3\delta)M + O_{\delta,W}\big(M[h_2(2^{-\kappa})+2^{-\kappa}]\big)\\
                    &+o_{\delta,\kappa,W}(M).\end{aligned} """),
    (r"""\qquad
  k(p)=\frac{A(p)-1}{p},""", r"""\\
  k(p)=\frac{A(p)-1}{p},"""),
    (r"""\qquad
  A(p)=(1-pu)^{-1},""", r"""\\
  A(p)=(1-pu)^{-1},"""),
    (r"""\qquad
  d=p+q-pq .""", r"""\\
  d=p+q-pq ."""),
    (r""" \lim_{t\downarrow0}\frac{\mathbb E \psi(\mathrm{Gamma}(t,1))-\psi(0)}t
   =\int_0^\infty \frac{\psi(z)-\psi(0)}{z}e^{-z}\,dz
   =\int_0^1\frac{\mathbb E \psi(E_p)-\psi(0)}p\,dp,""",
     r""" \begin{aligned}\lim_{t\downarrow0}\frac{\mathbb E \psi(\mathrm{Gamma}(t,1))-\psi(0)}t
   &=\int_0^\infty \frac{\psi(z)-\psi(0)}{z}e^{-z}\,dz\\
   &=\int_0^1\frac{\mathbb E \psi(E_p)-\psi(0)}p\,dp,\end{aligned}"""),
    (r"""h(q)=1-P_0+C_+X_q/Z,\qquad
      \Delta""", r"""h(q)=1-P_0+C_+X_q/Z,\\
      \Delta&"""),
    (r"""  \theta=1+m+\epsilon,\quad 0<m<1,\quad \beta=1-m,\quad
  e=(1-f)/\beta,\quad r=(1-h)/\beta,\quad
  \zeta=1-u-v,\quad \Delta=1-\beta(e+r).""",
     r"""  \begin{gathered}\theta=1+m+\epsilon,\quad 0<m<1,\quad \beta=1-m,\\
  e=(1-f)/\beta,\quad r=(1-h)/\beta,\quad
  \zeta=1-u-v,\quad \Delta=1-\beta(e+r).\end{gathered}"""),
    # Section 10.
    (r"""    K_p=\int\left(\frac{k(z)-k(p)}{p-z}+k(p)k(z)\right)dz
        =\int A(p) A(z)\frac{u(z)-u(p)}{p-z}\,dz\ge0 . """,
     r"""    \begin{aligned}K_p&=\int\left(\frac{k(z)-k(p)}{p-z}+k(p)k(z)\right)dz\\
        &=\int A(p) A(z)\frac{u(z)-u(p)}{p-z}\,dz\ge0 .\end{aligned} """),
    (r"""      C_\lambda&=\int \frac{(1-v(q))B(q)}{1+q\lambda}\,dq,\qquad
      H_\lambda=""", r"""      C_\lambda&=\int \frac{(1-v(q))B(q)}{1+q\lambda}\,dq,\\
      H_\lambda&="""),
    (r""" K_i^-=\frac{\alpha_0 e^{-\eta_1}}{1-\alpha_0p_0}
    \left[\min\{L_1(x_0),L_1(x_1)\}
          +e^{-x_1}\ln(1+\eta_0)
          +(1-e^{-x_0-\eta_0})P_1^-(s_1)\right] .""",
     r""" \begin{aligned}K_i^-=\frac{\alpha_0 e^{-\eta_1}}{1-\alpha_0p_0}
    \Bigl[&\min\{L_1(x_0),L_1(x_1)\}
          +e^{-x_1}\ln(1+\eta_0)\\
          &+(1-e^{-x_0-\eta_0})P_1^-(s_1)\Bigr] .\end{aligned}"""),
    (r""" \omega^-_{ij}=
    B_j^-(1-p_1+p_1 v_j^-)(S_i^-+K_i^-)
      +A_i^-(1-q_1+q_1 u_i^-)(T_j^-+K_j^{\prime-}). """,
     r""" \begin{aligned}\omega^-_{ij}={}&
    B_j^-(1-p_1+p_1 v_j^-)(S_i^-+K_i^-)\\
      &+A_i^-(1-q_1+q_1 u_i^-)(T_j^-+K_j^{\prime-}).\end{aligned} """),
    # Space between columns.
    (r"""       \Delta u&=(1+a)(y-x),&
       \Delta I_W""", r"""       \Delta u&=(1+a)(y-x),&
       \qquad\Delta I_W"""),
    (r"""       W_{\rm new}&=wvR""", r"""       \qquad W_{\rm new}&=wvR"""),
    # The five integers have the same length and the last one carries the period.
    (r"""\begin{array}{r}
      134893""", r"""\begin{array}{l}
      134893"""),
    (r"""       &b_p&=\frac{(1-\alpha p)/d""", r"""       &\qquad b_p&=\frac{(1-\alpha p)/d"""),
    (r"""       &b_q&=(1-q)/d+k(p).""", r"""       &\qquad b_q&=(1-q)/d+k(p)."""),
    (r"""     W_1&=b_q\langle D_1""", r"""     \qquad W_1&=b_q\langle D_1"""),
    (r"""     W_2&=\frac{\gamma""", r"""     \qquad W_2&=\frac{\gamma"""),
    (r"""r-az/2 & r\ge az""", r"""r-az/2 & \qquad r\ge az"""),
    (r"""r^2/(2az)& r<az""", r"""r^2/(2az)& \qquad r<az"""),
    (r"""\int_{\substack{0\le j,l\le s\\j+l\ge s}}""", r"""\int_{\quad\substack{0\le j,l\le s\\j+l\ge s}}"""),
]


def pandoc(text):
    p = subprocess.run(
        [pypandoc.get_pandoc_path(), '-f', 'markdown+tex_math_single_backslash-smart-citations', '-t', 'typst', '--wrap=none'],
        input=text, text=True, capture_output=True, check=True)
    if p.stderr:
        raise RuntimeError(p.stderr)
    return p.stdout


def number(n, sub):
    return n + (f'.{sub}' if sub else '')


def target(kind, n, sub):
    return '<' + {'Section': 'sec', 'Lemma': 'lemma', 'Theorem': 'theorem'}[kind] + f'-{n}' + (f'-{sub}' if sub else '') + '>'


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
            piece = re.sub(r'(?<!Lemma~3 )(?<!Lemma~6 )\((\d{1,2}[a-z]?|V|G\+?)\)', lambda m: '(#link(<eq-{}>)[{}])'.format(m[1].replace('+', 'plus'), m[1]) if m[1] in equations else m[0], piece)
            piece = re.sub(r'\b(Section|Lemma|Theorem) (\d+[A-Z]?)(?:\.(\d+))?(?![\d.]*\d)', lambda m: '#link({})[{}~{}]'.format(target(m[1], m[2], m[3]), m[1], number(m[2], m[3])), piece)
            piece = re.sub(r'\b(Sections|Lemmas) (\d+(?:(?:, | and )\d+)+)', lambda m: m[1] + ' ' + re.sub(r'\d+', lambda n: f'#link({target(m[1][:-1], n[0], None)})[{n[0]}]', m[2]), piece)
            out.append(piece)
        return ''.join(out)

    pieces = OPAQUE.split(text)
    return ''.join(p if i % 2 else plain(p) for i, p in enumerate(pieces))


def table(m):
    """An array as a Typst table. A rule under the first row is kept."""
    header = '\\hline' in m[2]
    align = {'c': 'center', 'l': 'left', 'r': 'right'}
    columns = [align[c] for c in m[1] if c in align]
    cells = []
    for row in m[2].replace('\\hline', '').split('\\\\'):
        row = [c.strip() for c in row.split('&')]
        cells += row + [''] * (len(columns) - len(row))
    out = ['[' + (pandoc(f'\\({c}\\)').strip() if c else '') + ']' for c in cells]
    if header:
        out[len(columns)] = 'table.hline(stroke: 0.4pt), ' + out[len(columns)]
    return f'#block(breakable: false, width: 100%, align(center, table(columns: {len(columns)}, align: ({", ".join(columns)}), {", ".join(out)})))'


def statement(m):
    return f'\n\nBEGINSTATEMENT{m[1]}X{m[2]}X{(m[3] or "").replace(" ", "Y").replace("-", "Z")}\n\n{m[4].strip()}\n\nENDSTATEMENT\n\n'


def convert(text):
    text = re.sub(r'\A# .*\n', '', text)
    for old, new in BREAKS:
        if text.count(old) != 1:
            raise SystemExit('Line break not applied: ' + old)
        text = text.replace(old, new)
    text, references = text.split('## References')
    arrays = []

    def array(m):
        arrays.append(m)
        return f'\n\nARRAYX{len(arrays) - 1}X\n\n'

    text = re.sub(r'\\\[\s*\\begin\{array\}\{([^}]*)\}(.*?)\\end\{array\}\s*\\\]', array, text, flags=re.S)
    tags = []

    def untag(m):
        tag = re.search(r'\\tag\{(\d+[a-z]?|V|G\+?)\}', m[1])
        tags.append(tag[1] if tag else '')
        return r'\[' + re.sub(r'\s*\\tag\{(?:\d+[a-z]?|V|G\+?)\}', '', m[1]).strip() + r'\]'

    text = re.sub(r'\\\[(.*?)\\\]', untag, text, flags=re.S)
    # Pandoc does not read the old font commands.
    text = re.sub(r'\{\\rm ([^{}]*)\}', r'{\\mathrm{\1}}', text)
    text = re.sub(r'\{\\bf ?([^{}]*)\}', r'{\\mathbf{\1}}', text)
    # Delimiters that Typst spaces and sizes only when they come in pairs.
    text = re.sub(r'\\big([\[(])', r'\\left\1', text)
    text = re.sub(r'\\big([\])])', r'\\right\1', text)
    text = re.sub(r'\|(S_[vw]|S|\\ln [swpq]|\\ln\\delta|\\partial_p k|z-p|dp|k\(p\)-\\alpha|\\ell\(p\)-\\gamma|\\det F_\{\\hat w\})\|', r'\\left|\1\\right|', text)
    text = re.sub(r'(f\(p\)|h\(q\)|\\dot k|\\dot\\ell)\|_', r'\\left.\1\\right|_', text)
    # Items with displayed formulas keep the text that follows the formula.
    text = re.sub(r'^\* .*?(?=\n\n)', lambda m: re.sub(r'\n(?!\* )', '\n  ', m[0]), text, flags=re.S | re.M)
    # Lemmas end where the proof begins. Theorems end with their formula.
    text = re.sub(r'^\*\*(Lemma) (\d+[A-Z]?)(?: \(([^)]*)\))?\.\*\* (.*?)(?=^\*Proof\.\*)', statement, text, flags=re.S | re.M)
    text = re.sub(r'^\*\*(Theorem) (\d+)()\.\*\* (.*?\\\]\n)', statement, text, flags=re.S | re.M)
    body = pandoc(text)
    body = re.sub(r'^<[^>\n]+>\n', '', body, flags=re.M)
    # Section labels from the printed numbers.
    body = re.sub(r'^(=+ (\d+)(?:\.(\d+))?\. .*)$', lambda m: f'{m[1]} <sec-{m[2]}' + (f'-{m[3]}' if m[3] else '') + '>', body, flags=re.M)
    count = iter(tags)
    # No line break between a letter and its hyphen.
    body = re.sub(r'\$-(?=[a-z])', '$#sym.wj;-', body)

    def display(m):
        if not (m[1].startswith(' ') and m[1].endswith(' ')):
            return m[0]
        return f'#eqn("{next(count)}")[${m[1]}$]'

    body = re.sub(r'\$([^$]*)\$', display, body)
    if next(count, None) is not None:
        raise RuntimeError('displayed equations were lost')
    body = cross_references(body, set(filter(None, tags)))
    names = lambda m: f'#statement("{m[1]} {m[2]}", "{m[1].lower()}-{m[2]}", note: "{m[3].replace("Y", " ").replace("Z", "-")}")['
    body = re.sub(r'BEGINSTATEMENT([A-Z][a-z]+)X(\d+[A-Z]?)X(\w*)\n', names, body)
    body = body.replace('ENDSTATEMENT', ']')
    # Give the last heading of the Section 10.9 table room for its units.
    body = body.replace('columns: (15.79%, 21.05%, 21.05%, 21.05%, 21.05%),',
                        'columns: (15%, 21%, 20%, 17%, 27%),')
    # Keep the command on one line, including the hyphen in the directory name.
    command = '`python3 -I -B sharper-bounds/certificates/widening/evaluate.py`'
    body = body.replace(command, '#box[' + command + ']')
    body = re.sub(r'ARRAYX(\d+)X', lambda m: table(arrays[int(m[1])]), body)
    body = body.replace('proof of Theorem 5', 'proof of Theorem~5')
    body = body.replace(' $square.stroked.tiny$', '#proof-end')
    items = [line[2:] for line in pandoc(references).splitlines() if line.startswith('+ ')]
    entries = '\n'.join(f'#reference("{i}")[{item}]' for i, item in enumerate(items, 1))
    return body + '\n#heading(level: 2, outlined: true)[References]\n' + entries + '\n'


def main():
    read = lambda name: (HERE / name).read_text(encoding='utf-8')
    source = HERE / 'build.typ'
    article = read('article.md')
    if '@@' in article and sys.argv[1:] != ['--draft']:
        raise SystemExit('article.md has unresolved marks')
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
