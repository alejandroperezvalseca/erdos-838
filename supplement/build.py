"""Typeset the English supplement with pypandoc_binary, typst and pypdf."""
from pathlib import Path
import re, json, subprocess, pypandoc, typst
from pypdf import PdfReader
here=Path(__file__).resolve().parent
def read(name):return (here/name).read_text()
def pandoc(s):
    p=subprocess.run([pypandoc.get_pandoc_path(),'-f','markdown+tex_math_single_backslash-smart-citations','-t','typst','--wrap=none'],input=s,text=True,capture_output=True,check=True)
    if p.stderr:raise ValueError(p.stderr)
    return p.stdout
text,refs=read('article.md').split('## References')
text=text.split('\n\n',3)[-1]
text=re.sub(r'\{\\rm ([^{}]*)\}',r'{\\mathrm{\1}}',text)
text=text.replace('{split}','{aligned}').replace('* Strong row.','**Strong row.**').replace('* Weak row.','**Weak row.**')
text=text.replace(r"{\bf1}",r"{\mathbf{1}}")
tags=[]
def untag(m):
    n=len(tags)
    tag=re.search(r'\\tag\{(\d+)\}',m[1])
    tags.append(tag[1] if tag else '')
    s=re.sub(r'\s*\\tag\{\d+\}', '',m[1]).strip()
    # Break long displays at existing operators or spaces, retaining the tags.
    cuts={9:r'+\tfrac12\zeta_q',14:r'+2Z\int',17:'b_p=',20:'G(v)=',27:r'\bar b=',32:'-W[',34:'j_*=',38:r'P_\pm=',40:r'+\vartheta',52:'k_p=',58:'A=1.14',75:'(d_0,d_1',79:'H_0H_3',85:'P=TB',95:'A=M_0',99:'D^*=V'}
    if n in cuts:
        if n==85:s=s.replace('&','')
        assert s.count(cuts[n])==1
        left,right=s.split(cuts[n])
        left=re.sub(r'\\q?quad\s*$','',left.rstrip())
        aligned=r'\begin{aligned}' in s
        sep=r'\\ ' + (r'&\quad ' if aligned and n!=85 else '')
        s=left+sep+cuts[n]+right
        if not aligned:s=r'\begin{gathered}'+s+r'\end{gathered}'
    return r'\['+s+r'\]'
text=re.sub(r'\\\[(.*?)\\\]',untag,text,flags=re.S)
assert list(filter(None,tags))==list(map(str,range(1,21)))
body=pandoc(text)
body=body.replace(r'39 \/ 40 & s',r'39 \/ 40 & quad s').replace('1 & upright("otherwise")','1 & quad upright("otherwise")')
body=body.replace('row ") p & U_q','row ") p & quad U_q').replace('row ") q & U_q','row ") q & quad U_q')
body=re.sub(r" (`[0-9a-f]{64}`)\. The root",r"\n#align(center)[\1]\nThe root",body)
body=body.replace("21.43%, 28.57%, 28.57%, 21.43%", "16%, 7%, 9%, 68%").replace("23.08%, 23.08%, 23.08%, 30.77%", "18%, 13%, 46%, 23%")
body=re.sub(r'^<[^>\n]+>\n','',body,flags=re.M)
body=re.sub(r'^(=+ (\d+)(?:\.(\d+))?\. .*)$',lambda m:m[1]+' <sec-'+m[2]+('-'+m[3] if m[3] else '')+'>',body,flags=re.M)
idx=iter(enumerate(tags))
def convert(m):
    if not(m[1].startswith(' ') and m[1].endswith(' ')):return m[0]
    n,tag=next(idx)
    return f'#eqn("{tag}","{n}")[{m[0]}]'
body=re.sub(r'\$([^$]*)\$',convert,body)
assert next(idx,None) is None
def links(s,sec):
    s=re.sub(r'\\\[(1|2)(, §[\d.]+)?\\\]',r'#link(<ref-\1>)[\\[\1\2\\]]',s)
    s=re.sub(r'\bSection (\d+(?:\.\d+)?)(?![\d.]?\d)(?! of #link)',lambda m:'#link(<sec-'+m[1].replace('.','-')+'>)[Section~'+m[1]+']',s)
    def eq(m):
        k=m[1]
        # In Section 1, (19) and (20) refer to Sharper bounds.
        # The guide and Sections 11 and 12 refer to our local equations.
        base=k=='G+' or k.startswith('36') or int(k)>20 or (sec==1 and k in ('19','20'))
        dest='ref-1' if base else 'eq-'+k
        return '#link(<'+dest+'>)['+m[0]+']'
    s=re.sub(r'\bLemma (6|7A?)\b',r'#link(<ref-1>)[Lemma~\1]',s)
    return re.sub(r'\((G\+|36[a-z]|[12]?\d)\)',eq,s)
sec=0
lines=[]
for line in re.sub(r"\$[^$]*\$",lambda m:m[0].replace("\n","␤"),body).splitlines():
    if m:=re.match(r'== (\d+)\.',line):sec=int(m[1])
    parts=re.split(r'(\$[^$]*\$)',line)
    lines.append(''.join(x if i%2 else links(x,sec) for i,x in enumerate(parts)))
body='\n'.join(lines).replace("␤","\n")
# Compact introductory notes and keep short formulas together across pages.
body=body.replace('#strong[Method.]', '#block(width: 100%)[\n#set text(size: 10pt)\n#strong[Method.]')
body=body.replace('== 1. Input', ']\n\n== 1. Input',1)
for inline in (r'$1 + q ell lt.eq 2 \, med 1 + p k lt.eq 102$', '$F^0 = sum D^0$'):
    body=body.replace(inline, '#box['+inline+']')
body=body.replace('with functional $Q$', 'with functional~$Q$')
body=body.replace('Sections 11 and 12', 'Sections #link(<sec-11>)[11] and #link(<sec-12>)[12]')
body=body.replace('Sections 5 to 8', 'Sections #link(<sec-5>)[5] to #link(<sec-8>)[8]')
body+='\n\n== References\n'
for i,item in enumerate(refs.strip().split('\n\n'),1):
    body+=f'#reference("{i}")[{pandoc(item[4:]).strip()}]\n'
source=here/'build.typ'
source.parent.mkdir(exist_ok=True)
source.write_text('\n'.join([read('style.typ'),read('opening.typ'),body]))
try:
    data,warnings=typst.compile_with_warnings(str(source),root=str(here),timestamp=1798416000,ignore_system_fonts=True)
except typst.TypstError as e:
    print(e.diagnostic);raise SystemExit(1)
for w in warnings:print(w.diagnostic)
target=here/'supplement.pdf'
target.write_bytes(data)
wide=json.loads(typst.query(str(source),'<overflow>',field='value',root=str(here),ignore_system_fonts=True))
print(len(PdfReader(target).pages),'pages',len(wide),'overflows',wide)

if wide or warnings:raise SystemExit('Check typesetting diagnostics')
