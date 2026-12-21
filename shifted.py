"""Independent constructions and replay of symmetric and asymmetric rings.

make(r, padding, mode) returns adjacency, block lists and two cycles.
The first t vertex labels are the junctions. Each example is checked from
its edge set, including paths not using the prescribed entrance.
"""
from collections import Counter, deque
from fractions import Fraction
import sys

SHORT = {4:[1,2,3,1], 5:[1,2,4,3,1], 6:[1,2,3,4,2,1],
         7:[1,2,3,5,4,2,1], 8:[1,2,3,1,4,3,2,1]}


def shifts(m,scale):
    if scale==2:
        off = int(m%3==0)
        return [(off+i)%3+1 for i in range(m)]
    if m <= 8:
        return SHORT[m]
    d = [(min(i,m+1-i)-1)%3+1 for i in range(1,m+1)]
    d[m//2-1:m//2+1] = [4,5]
    return d


def parameters(r,mode,junctions):
    if r < 2:
        raise ValueError('r must be at least two')
    if mode == 'girth':
        scale = (Fraction(2) if r<=3 else Fraction(3,2) if r<=5
                 else Fraction(4,3) if r<=7 else Fraction(1))
        t = int(scale*r)+1
        low = {4:4,6:6,8:8}.get(r,r-1)
        return t,(low,r+1,r),scale
    if mode == 'unit':
        return r+1,(r+1,)*3,1
    if mode == 'uniform':
        t = r if junctions is None else junctions
        if t < r:
            raise ValueError('too few junctions')
        return t,(r,)*3,1
    if mode in ('gap','unique'):
        base = r+(mode=='unique')
        return base+1,(max(1,base-2),base,base-1),1
    raise ValueError(mode)


def make(r,padding=0,mode='girth',junctions=None):
    t,sizes,scale = parameters(r,mode,junctions)
    short = mode in ('gap','unique')
    special = mode in ('unique','unit','girth')
    n = t*(1+(1 if short else 0)+(1 if short else 2)*(9+sum(sizes)))
    n += padding-special
    adj = [set() for _ in range(n)]
    def add(a,b):
        assert a!=b and a not in adj[b]
        adj[a].add(b)
        adj[b].add(a)

    pos = t
    blocks,ring,other = [],[],[]
    for i in range(t):
        halves = []
        alt = []
        if short:
            add(i,pos)
            add((i+1)%t,pos)
            halves.append([pos])
            alt.append([pos])
            pos += 1
        for side in range(int(short),2):
            j = (i+side)%t
            half = []
            core = []
            paths = {}
            witness = i==0 and side==int(short)
            for v in range(9):
                core.append(pos)
                half.append(pos)
                pos += 1
                if v in (2,4,7):
                    size = sizes[(2,4,7).index(v)]
                    if witness and v==4 and special:
                        size -= 1
                    if i==1 and side==1 and v==4:
                        size += padding
                    d = shifts(size,scale) if mode=='girth' else [1]*size
                    assert len(d)==size
                    assert all(1<=x<t and x<=scale*min(k+1,size-k) for k,x in enumerate(d))
                    if mode=='girth':
                        assert all(len(set(d[k:k+3]))==3 for k in range(size-2))
                    paths[v] = list(range(pos,pos+size))
                    for shift in d:
                        add(pos,(j+shift)%t)
                        half.append(pos)
                        pos += 1
            for a,b in zip(half,half[1:]):
                add(a,b)
            for a,b in [(0,6),(1,4),(2,5),(3,8),(4,7)]:
                add(core[a],core[b])
            add(half[-1],j)
            halves.append(half)
            alt.append(([core[0],core[1],core[4],core[3]] + paths[2][::-1]
                        + [core[2],core[5],core[6],core[7]] + paths[7] + [core[8]])
                       if witness else half)
        add(halves[0][0],halves[1][0])
        blocks.append(halves[0][::-1]+halves[1])
        ring += [i]+blocks[-1]
        other += [i]+alt[0][::-1]+alt[1]
    assert pos==n
    for cycle,length in ((ring,n),(other,n-r)):
        assert len(set(cycle))==len(cycle)==length
        assert all(a in adj[b] for a,b in zip(cycle,cycle[1:]+cycle[:1]))
    assert min(map(len,adj))==3
    if mode=='uniform':
        assert max(map(len,adj))==6*r+2+padding
    if short:
        assert max(map(len,adj))==3+sum(sizes)+padding
    return adj,blocks,ring,other



def girth(adj):
    best=len(adj)
    for s in range(len(adj)):
        dist={s:0}
        Q=deque([s])
        while Q:
            a=Q.popleft()
            if 2*dist[a]>=best:continue
            for b in adj[a]:
                if b not in dist:
                    dist[b]=dist[a]+1
                    Q.append(b)
                elif dist[b]>=dist[a]:
                    best=min(best,dist[a]+1+dist[b])
    return best


def verify_connectivity(adj):
    n=len(adj)
    sys.setrecursionlimit(2*n+100)
    for banned in range(n):
        # Independently check every one-vertex deletion for articulation
        # points by the standard low-link depth-first search.
        order=[0]*n
        clock=0
        def visit(v,parent):
            nonlocal clock
            clock+=1
            order[v]=low=clock
            children=0
            for w in adj[v]:
                if w==banned or w==parent:continue
                if order[w]:low=min(low,order[w])
                else:
                    childlow=visit(w,v)
                    if parent!=-1:
                        assert childlow<order[v],(banned,v)
                    children+=1
                    low=min(low,childlow)
            assert parent!=-1 or children==1
            return low
        visit(int(banned==0),-1)
        assert clock==n-1



def systems(adj,blocks,budget):
    """Count every block-covering cycle by loss through budget.
    A connected projection has no cycle until its last block is inserted.
    Each path is counted once, in increasing order of its junction labels.
    """
    t = len(blocks)
    allrows = []
    for block in blocks:
        order = len(block)
        local = set(block)
        row = Counter()
        for s in block:
            for q in adj[s]-local:
                assert q<t
                def walk(v,used):
                    for w in adj[v]:
                        if w<t:
                            if w>q:
                                loss = order-len(used)
                                if loss<=budget:
                                    row[q,w,loss] += 1
                        elif w not in used:
                            used.add(w)
                            walk(w,used)
                            used.remove(w)
                walk(s,{s})
        allrows.append(row)
    states = Counter({((0,)*t,tuple(range(t)),0):1})
    for step,row in enumerate(allrows):
        nxt = Counter()
        for (degrees,part,loss),cnt in states.items():
            for (a,b,c),mult in row.items():
                if loss+c>budget or degrees[a]==2 or degrees[b]==2:
                    continue
                if (part[a]==part[b]) != (step==t-1):
                    continue
                deg = list(degrees)
                deg[a] += 1
                deg[b] += 1
                lo,hi = sorted((part[a],part[b]))
                fresh = tuple(lo if x==hi else x for x in part)
                nxt[tuple(deg),fresh,loss+c] += cnt*mult
        states = nxt
    return {c:m for (deg,part,c),m in states.items() if deg==(2,)*t and len(set(part))==1}


def check(r,padding,mode,junctions=None):
    adj,blocks,ring,other = make(r,padding,mode,junctions)
    t = len(blocks)
    if t>=3:
        verify_connectivity(adj)
    if mode=='girth':
        assert girth(adj)==5
        assert len(adj)==({2:154,3:258,4:314,5:391,6:512,7:609,8:620}
                          .get(r,(r+1)*(6*r+19)-1))+padding
    elif mode=='gap':
        assert len(adj)==max(45,(r+1)*(3*r+8))+padding
    elif mode=='unique':
        assert len(adj)==(r+2)*(3*r+11)-1+padding
    elif mode=='unit':
        assert len(adj)==(r+1)*(6*(r+1)+19)-1+padding
    else:
        assert len(adj)==t*(6*r+19)+padding
    counts = systems(adj,blocks,r)
    assert set(counts)=={0,r} and counts[0]==1
    if mode in ('unit','girth','unique'):
        assert counts[r]==1
    print(mode,'r',r,'t',t,'padding',padding,'vertices',len(adj),
          'connected cycles by loss',dict(sorted(counts.items())),flush=True)


if __name__=='__main__':
    for r in (2,3,4,5):
        for mode in ('gap','unique','unit','uniform'):
            for padding in (0,2):
                check(r,padding,mode)
    check(3,0,'uniform',6)
    for r in range(2,11):
        for padding in (0,1):
            check(r,padding,'girth')

