"""Direct graph and finite checks for the 3-connected girth-five examples."""
from collections import Counter,deque
import sys


def shifts(r):
        d=[(min(i,r+1-i)-1)%3+1 for i in range(1,r+1)]
        d[r//2-1:r//2+1]=[4,5]
        return d


def make(r,padding):
    n=(6*r+19)*r-1+padding
    adj=[set() for _ in range(n)]
    def add(a,b):
        assert a!=b and a not in adj[b]
        adj[a].add(b)
        adj[b].add(a)

    pos=r
    blocks=[]
    # First r vertices are singletons. Remaining labels are consecutive
    # within each piece in forward order, including the left piece.
    for i in range(r):
        halves=[]
        for j in (i,(i+1)%r):
            half=[]
            core=[]
            for v in range(9):
                core.append(pos)
                half.append(pos)
                pos+=1
                if v in [2,4,7]:
                    size=r
                    if i==0 and j==0:
                        if v==4:size-=1
                        if v==2:size+=padding
                    d=shifts(size)
                    assert all(1<=x<=min(k+1,size-k) for k,x in enumerate(d))
                    assert all(len(set(d[k:k+3]))==3 for k in range(size-2))
                    for shift in d:
                        add(pos,(j+shift)%r)
                        half.append(pos)
                        pos+=1
            for a,b in zip(half,half[1:]):add(a,b)
            for a,b in [(0,6),(1,4),(2,5),(3,8),(4,7)]:add(core[a],core[b])
            add(half[-1],j)
            halves.append(half)
        add(halves[0][0],halves[1][0])
        blocks.append(halves[0][::-1]+halves[1])
    assert pos==n
    ring=[]
    for i,b in enumerate(blocks):ring+=[i]+b
    assert len(set(ring))==n and all(a in adj[b] for a,b in zip(ring,ring[1:]+ring[:1]))
    assert min(map(len,adj))==3
    return adj,blocks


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


def systems(adj,blocks,r):
    # Count every path in a block from one singleton incidence to another.
    # These counts do not rely on marked-edge restrictions, the bridge or
    # the shift formula. Singleton labels may coincide. A complete choice
    # with degree 2 at each singleton gives a union of cycles.
    allrows=[]
    for block in blocks:
        order=len(block)
        local=set(block)
        row=Counter()
        for s in block:
            for q in adj[s]-local:
                assert q<r
                def walk(v,used):
                    for w in adj[v]:
                        if w<r:
                            if w>=q and (w>q or s<v):
                                loss=order-len(used)
                                if loss<=r:row[q,w,loss]+=1
                        elif w not in used:
                            used.add(w)
                            walk(w,used)
                            used.remove(w)
                walk(s,{s})
        allrows.append(row)
    states=Counter({((0,)*r,0):1})
    for row in allrows:
        nxt=Counter()
        for (degrees,loss),cnt in states.items():
            for (a,b,c),mult in row.items():
                if loss+c>r:continue
                deg=list(degrees)
                deg[a]+=1
                deg[b]+=1
                if max(deg)<=2:nxt[tuple(deg),loss+c]+=cnt*mult
        states=nxt
    return {c:m for (degrees,c),m in states.items() if degrees==(2,)*r}


if __name__ == '__main__':
    # t junctions, target loss t-1. Check separately with optional padding.
    for t,padding in [(11,0),(11,3),(12,0)]:
        adj,blocks=make(t,padding)
        assert girth(adj)==5
        verify_connectivity(adj)
        counts=systems(adj,blocks,t)
        assert {k:m for k,m in counts.items() if k<t}=={0:1,t-1:1}
        print(len(adj),'vertices, girth five, connectivity three, unique losses 0 and', t-1)
