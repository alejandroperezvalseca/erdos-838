"""Segundo pase conforme a §12.3. Mantiene intactos los registros de la primera pasada."""
import sys, pathlib, json, struct, subprocess, contextlib
from fractions import Fraction
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import verificar as V
import entradas as E
from verificar import check, Path, sha, obj
TABLE={73:[51],74:[50,51,52,53],75:[55]}
REFERENCE=(.28,4,14)
def first(mode,folder):
    # La condición final de verificar.run debe señalar solo las incidencias de §12.3.
    try:V.run(mode,folder)
    except ValueError as ex:
        if ex.args!=(('hay inferiores no concluyentes',),):raise
    else:raise ValueError('no se reprodujo la lista inicial de incidencias')
    s=(folder/'resumen.json').read_bytes()
    record=json.loads(s)
    r={k:record[k] for k in ('manifiesto','grupos','parejas','inferiores','peor','fallos')}
    r['resumen_sha256']=sha(s)
    expected={(i,1,0,j,8) for i in TABLE for j in TABLE[i]}
    check(len(r['fallos'])==6 and {tuple(a[:5]) for a in r['fallos']}==expected,'incidencias')
    return r
@contextlib.contextmanager
def add_reference(i):
    # Reutiliza el mismo generador con una sola adición a la lista de referencias.
    standard=E.plan
    k,alpha,refs=standard(i,1)
    check(k==40 and len(E.knots(i,1))==4)
    def extended(h,g):
        check((h,g)==(i,1))
        return k,alpha,refs+[REFERENCE]
    E.plan=extended
    try:yield
    finally:E.plan=standard

def compare(blob,old,js):
    width=41
    count=0;changed=0
    check(len(blob)==8*width*4*len(js))
    for idx,(v,) in enumerate(struct.iter_unpack('<d',blob)):
        pair,h=divmod(idx,width);s,b=divmod(pair,len(js))
        offset=((s*146+js[b])*width+h)*8
        baseline=struct.unpack_from('<d',old,offset)[0]
        check(v>=baseline,'retroceso',idx)
        if not 4<=h<=14:check(blob[8*idx:8*idx+8]==old[offset:offset+8],'fuera de solape',idx)
        changed+=v>baseline
        count+=1
    return count,changed
def main(mode,root,dest,frozen):
    check(mode in ('completo','auditar','suplemento'))
    audit=mode=='auditar'
    root=Path(root);dest=Path(dest);frozen=Path(frozen)
    firstpass=first('completo' if mode=='completo' else 'auditar',root)
    if mode=='completo':V.put(frozen,json.dumps(firstpass,indent=2).encode())
    check(json.loads(frozen.read_bytes())==firstpass,'primera pasada fijada')
    if not audit:dest.mkdir(exist_ok=True)
    def retain(path,data):
        if not audit:V.put(path,data)
        check(path.read_bytes()==data,'registro suplementario',path)
    manifest=dict(primera=firstpass['manifiesto'],fijada=sha(frozen.read_bytes()),
                  fuente=sha(Path(__file__).read_bytes()),tabla=TABLE,referencia=REFERENCE)
    retain(dest/'manifiesto.json',obj(manifest))
    mid=sha(obj(manifest))
    count=changed=0
    extra={}
    for i,js in TABLE.items():
        path=dest/f's{i:03d}-g01'
        with add_reference(i):
            buf=V.make(i,1,js)
            if not audit and not path.with_suffix('.json').exists():
                result=subprocess.run(['./filas'],input=buf,capture_output=True,check=True)
                print(result.stderr.decode().strip())
                r=V.evidence(i,1,js,buf,result.stdout,mid)
                retain(path.with_suffix('.bin'),result.stdout)
                retain(path.with_suffix('.json'),obj(r))
            r=V.audit_one(path,i,1,js,buf,mid)
            extra[i]=r
            check(r['passed'],'suplemento no concluyente',i,r['fallos'])
            a,b=compare(path.with_suffix('.bin').read_bytes(),(root/(path.name+'.bin')).read_bytes(),js)
            count+=a;changed+=b
            print('suplemento',i,'cantidad',a,'mejoras',b,'peor',r['worst'],flush=True)
    check(count==984)
    for ext in ('.bin','.json'):
        check({p.name for p in dest.glob('s*-g*'+ext)}=={f's{i:03d}-g01'+ext for i in TABLE})
    minima=[];tot=0
    for i,g in E.groups:
        old=json.loads((root/f's{i:03d}-g{g:02d}.json').read_bytes())
        for j in range(146):
            rec=extra[i] if g==1 and j in TABLE.get(i,[]) else old
            jj,s,h,v,b=rec['minima'][rec['js'].index(j)]
            check(jj==j)
            diff=Fraction(float.fromhex(v))-Fraction(b,1000000)
            check(diff>0,i,g,j,s,h,v,b)
            minima.append((diff,i,g,s,j,h,v,b))
            tot+=rec['n']*(rec['k']+1)
    check(len(minima)==20294 and tot==2621138)
    worst=min(minima)
    out=dict(manifiesto=mid,nuevos=count,mejoras=changed,igualdad_fuera=6*4*(41-11),
             grupos=len(E.groups),perfiles=len(minima),parejas=71978,inferiores=tot,
             peor=[str(worst[0]),*worst[1:]],registros={i:sha(obj(r)) for i,r in extra.items()})
    retain(dest/'resumen.json',obj(out))
    print('ACEPTADO',out,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
