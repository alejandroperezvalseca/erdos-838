"""Integer comparisons for the conditional bound via the five rows in Section 14."""
from fractions import Fraction as Q

def bridge():
    M=10**17
    grid=[Q(v,10**8) for v in (38483644,59015102,71562128,72178400,80267226,81978187)]
    rows=[
        (Q(14001,20000),0,Q(77950485925286167,3000000000000000000),134893233714367145),
        (Q(8001,20000),0,Q(5331998405564551,60000000000000000),108017026978962105),
        (Q(2001,20000),0,Q(183741979280013399,1000000000000000000),100085828052214486),
        (Q(1,4),Q(173,200),0,102691086982704856),
        (Q(1,5),Q(7,4),0,100422727111004905)]
    L=2*sum(Q(1,j*3**j)for j in range(1,48,2))
    t=lo=up=grid[0]
    A=t*t/3
    H=Q(0)
    if t<=0 or len(grid)!=len(rows)+1:raise ValueError('grid')
    for x,y,(m,a,s,k) in zip(grid,grid[1:],rows):
        v=y/x
        if not (v>1 and m>0 and a>=0 and s>=0 and k>M):raise ValueError('interval')
        i,j=m.numerator,m.denominator
        r=v.numerator**i*M**j
        z=v.denominator**i
        if not k**j*z<=r<(k+1)**j*z:raise ArithmeticError('root')
        t+=(1+a)*(y-x)
        A+=(1+a)*lo*x*(v*v*k/M-1)/(2+m)
        H+=s*up*(Q(k+1,M)-1)/(m*L*x)
        lo*=v*k/M
        up*=v*(k+1)/M
    if not t<1:raise ArithmeticError('width')
    lower=(A+(1-t)*lo)/(H+up/grid[-1])
    if not lower>Q(395009887875,10**12):raise ArithmeticError('bound')
    return t,lower
if __name__=='__main__':
    t,bound=bridge()
    if int(bound*10**17)!=39500988787561045 or t!=Q(2299230081,2500000000):raise ArithmeticError('final check')
    print('final u',t)
    print('conditional lower * 10^17 rounded down',int(bound*10**17))
