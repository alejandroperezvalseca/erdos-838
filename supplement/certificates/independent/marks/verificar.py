import os,subprocess,pathlib,sys,hashlib,time,json,functools,struct
from fractions import Fraction
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import entradas as E
from entradas import check
import flint
def pack(it): return b''.join(map(E.pair,it))
@functools.cache
def common(): return pack(E.common())
@functools.cache
def z(k): return pack(E.bern(k))
@functools.cache
def weak(j,g): return pack(E.weak(j,g))
def make(i,g,js):
    k,_,refs=E.plan(i,g)
    n=len(E.knots(i,g))
    header=f'{k} {n} {len(js)} {len(refs)}\n'+''.join(f'{r.hex()} {l} {h}\n' for r,l,h in refs)
    return header.encode()+common()+z(k)+pack(E.strong(i,g))+b''.join(weak(j,g) for j in js)
def analyse(i,g,js,data):
    k,alpha,refs=E.plan(i,g)
    n=len(E.knots(i,g))
    check(len(data)==8*(k+1)*n*len(js))
    a=struct.unpack('<'+'d'*(len(data)//8),data)
    check(all(map(E.math.isfinite,a)))
    minima=[]
    for b,j in enumerate(js):
        bound=(634,704,2500,2620)[2*(i<=1)+(j==0)]
        v,idx,h=min((a[(s*len(js)+b)*(k+1)+h],s,h) for s in range(n) for h in range(k+1))
        margin=Fraction(v)-Fraction(bound,1000000)
        minima.append((margin,j,idx,h,v.hex(),bound))
    m=min(minima)
    return dict(i=i,g=g,js=js,k=k,n=n,alpha=alpha,refs=refs,
                minima=[[j,s,h,v,b] for _,j,s,h,v,b in minima],
                worst=[str(m[0]),*m[1:]],passed=m[0]>0)
pilots=[(0,1),(90,1),(124,40),(134,1),(1,1),(68,1),(81,1),(99,1),(101,1),(120,1),(121,1),(121,40)]
sample=[0,1,46,87,100,112,124,138,145]
Path=pathlib.Path
def sha(data): return hashlib.sha256(data).hexdigest()
def obj(o): return (json.dumps(o,sort_keys=True,ensure_ascii=False,indent=1)+'\n').encode()
def put(path,data):
    if path.exists():
        check(path.read_bytes()==data,'cambio al reanudar',path)
        return
    temp=path.with_suffix(path.suffix+'.tmp')
    temp.write_bytes(data)
    temp.replace(path)
def manifest():
    files='compilar run.sh entradas.py filas.cpp filas verificar.py pruebas.py contraste.py suplemento.py'.split()
    return dict(archivos={f:sha(Path(f).read_bytes()) for f in files},
        compilador=subprocess.check_output(['clang++','--version']).decode(),
        compilacion=Path('compilar').read_text(),python=sys.version,flint=flint.__version__,
        bits=E.ctx.prec,orden='tangente, débil, Kθ; IEEE754 binary64 little-endian',
        grupos=E.groups,planes=E.plans,umbrales=[634,704,2500,2620],denominador=1000000)
def evidence(i,g,js,buf,data,mid):
    r=analyse(i,g,js,data)
    param=[i,g,js,E.plan(i,g),len(E.knots(i,g))]
    r.update(entrada=sha(buf),salida=sha(data),manifiesto=mid,parametros=sha(obj(param)))
    r['fallos']=[]
    for idx,(v,) in enumerate(struct.iter_unpack('<d',data)):
        b,h=divmod(idx,r['k']+1);s,jj=divmod(b,len(js));j=js[jj]
        thresh=(2620 if j==0 else 2500) if i<2 else (704 if j==0 else 634)
        u,d=v.as_integer_ratio()
        if u*1000000<=thresh*d:r['fallos'].append([s,j,h,v.hex(),thresh])
    check(r['passed']==(not r['fallos']))
    return r
def audit_one(path,i,g,js,buf,mid):
    data=path.with_suffix('.bin').read_bytes()
    r=evidence(i,g,js,buf,data,mid)
    check(obj(r)==path.with_suffix('.json').read_bytes(),'auditoría',path)
    return r
def run(mode,folder):
    check(mode in ['piloto','completo','auditar','auditar-piloto'])
    audit=mode.startswith('auditar')
    pilot='piloto' in mode
    folder=Path(folder)
    if not audit:folder.mkdir(exist_ok=True)
    mid=obj(manifest())
    if not audit:put(folder/'manifiesto.json',mid)
    check((folder/'manifiesto.json').read_bytes()==mid,'manifiesto')
    mid=sha(mid)
    jobs=pilots if pilot else E.groups
    js=sample if pilot else list(range(146))
    cache=set()
    results=[]
    # Intercalar regímenes para detectar pronto deficiencias de cobertura.
    priority=[(i,1) for i in [82,79,80,83,84,78,77,85,76,59,60,67,69,70,93,94,98,100,106,109,110,125,130]]+pilots
    for i,g in dict.fromkeys(priority+jobs):
        if (i,g) not in jobs:continue
        start=time.monotonic()
        path=folder/f's{i:03d}-g{g:02d}'
        check((i,g) not in cache)
        cache.add((i,g))
        buf=make(i,g,js)
        if not audit and not path.with_suffix('.json').exists():
            if path.with_suffix('.bin').exists():
                # Se interrumpió entre el volcado y el registro. Comparar bit a bit.
                print('reanudando',path,flush=True)
            cp=subprocess.run(['./filas'],input=buf,capture_output=True)
            if cp.returncode!=0:
                print(cp.stderr,flush=True);raise RuntimeError(path)
            r=evidence(i,g,js,buf,cp.stdout,mid)
            put(path.with_suffix('.bin'),cp.stdout)
            put(path.with_suffix('.json'),obj(r))
            print(cp.stderr.decode().strip(),flush=True)
        r=audit_one(path,i,g,js,buf,mid)
        results.append(r)
        print(len(results),path,'fallos',len(r['fallos']),'margen x 1e6',float(Fraction(r['worst'][0]))*1e6,'s',round(time.monotonic()-start,3),flush=True)
    check(cache==set(jobs))
    for ext in ('.bin','.json'):
        check({p.name for p in folder.glob('s*-g*'+ext)}=={f's{i:03d}-g{g:02d}'+ext for i,g in cache},'conjunto')
    total=sum(r['n']*len(js)*(r['k']+1) for r in results)
    pairs=sum(r['n']*len(js) for r in results)
    if not pilot:check((len(cache),pairs,total)==(139,71978,2621138))
    worst=min((Fraction(r['worst'][0]),r['i'],r['g'],*r['worst'][1:]) for r in results)
    failures=[[r['i'],r['g'],*err] for r in results for err in r['fallos']]
    summary=dict(manifiesto=mid,grupos=len(cache),parejas=pairs,inferiores=total,
                 peor=[str(worst[0]),*worst[1:]],fallos=failures,
                 registros={f"s{r['i']:03d}-g{r['g']:02d}":sha(obj(r)) for r in results})
    if not audit:put(folder/'resumen.json',obj(summary))
    check((folder/'resumen.json').read_bytes()==obj(summary))
    print(len(cache),pairs,total,'peor',worst,'fallos',len(failures),flush=True)
    check(not failures,'hay inferiores no concluyentes')
if __name__=='__main__':run(*sys.argv[1:])
