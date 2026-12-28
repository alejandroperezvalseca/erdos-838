import sys, pathlib, random, math, struct, subprocess
from fractions import Fraction as F
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import verificar as V
from entradas import check
import entradas as E
def reject(f):
    try:f()
    except ValueError:return
    raise RuntimeError('se aceptó una alteración')
def binary(variant,success=False):
    p=subprocess.run(['./filas'],input=variant,capture_output=True)
    check((p.returncode==0)==success,p.stderr)
    return p.stdout if success else p.stderr
def arithmetic():
    rng=random.Random(938551)
    edge=[-1.,-0.,0.,1.,-5e-324,5e-324,2.**-1022,-2.**-1022,
          math.nextafter(1.,0),math.nextafter(1.,2.)]
    cases=[(a,a,b,b) for a in edge for b in edge]
    def scalar():return math.ldexp(rng.uniform(-1,1),rng.randint(-1050,480))
    for _ in range(5000):cases.append((*sorted([scalar(),scalar()]),*sorted([scalar(),scalar()])))
    req=f'{len(cases)}\n'.encode()+b''.join(struct.pack('<dddd',-a,b,-c,d) for a,b,c,d in cases)
    r=subprocess.run(['./filas','ensayo'],input=req,capture_output=True,check=True)
    check(len(r.stdout)==len(cases)*48)
    for case,values in zip(cases,struct.iter_unpack('<6d',r.stdout)):
        a,b,c,d=map(F,case)
        products=[a*c,a*d,b*c,b*d]
        for (lo,hi),l,h in zip([(a+c,b+d),(a-d,b-c),(min(products),max(products))],values[::2],values[1::2]):
            check(l<=lo<=hi<=h and math.nextafter(l,math.inf)>lo and math.nextafter(h,-math.inf)<hi)
    print(len(cases),'casos de aritmética exacta')
def controls():
    reject(lambda:E.exact(E.P+E.Poly([1])))
    i,g,js=81,1,[0,145]
    buf=V.make(i,g,js)
    check(b'hueco' in binary(buf.replace(b' 0 9\n',b' 1 9\n',1)))
    check(b'entrada corta' in binary(buf[:-3]))
    check(b'entrada larga' in binary(buf+b'!'))
    check(b'intervalo' in binary(buf[:-16]+struct.pack('<dd',1.,-2.)))
    check(b'intervalo' in binary(buf[:-16]+struct.pack('<dd',1.,math.nan)))
    data=binary(buf,True)
    check(data==binary(buf,True),'no reproducible')
    check(V.analyse(i,g,js,data)['passed'])
    reject(lambda:V.analyse(i,g,js,data[:-8]))
    reject(lambda:V.analyse(i,g,js,struct.pack('<d',math.inf)+data[8:]))
    for ii in [1,2]:
        for jj,b in [(0,2620 if ii==1 else 704),(145,2500 if ii==1 else 634)]:
            v=float(F(b,10**6))
            for direction in [-math.inf,math.inf]:
                y=math.nextafter(v,direction)
                a=struct.pack('<d',y)*(len(E.knots(ii,1))*(E.plan(ii,1)[0]+1))
                r=V.evidence(ii,1,[jj],b'',a,'test')
                check(r['passed']==(direction>0))
    r=V.evidence(i,g,js,buf,data,'test')
    tamper=bytes([data[0]^1])+data[1:]
    check(V.evidence(i,g,js,buf,tamper,'test')['salida']!=r['salida'])
    # Anular m0 en la entrada completa debe hacer fracasar la desigualdad.
    off=buf.index(b'\n')
    for _ in E.plan(i,g)[2]:off=buf.index(b'\n',off+1)
    off+=1+16
    bad=binary(buf[:off]+bytes(16)+buf[off+16:],True)
    check(not V.analyse(i,g,js,bad)['passed'])
    print('controles negativos y repetición bit a bit OK')
arithmetic()
controls()
