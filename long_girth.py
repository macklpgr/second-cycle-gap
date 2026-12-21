"""Balanced expansions at 1 and 6, for exact odd girth G and exact gap r."""
from collections import deque
from shifted import girth


def tests(n,Y,M,second):
    adj=[[] for _ in range(n)]
    force={}
    for a,b in Y+M:adj[a].append(b);adj[b].append(a)
    for a,b in M:force[a]=b;force[b]=a
    def paths(end,broken):
        mandatory=sum(1<<i for i in force)
        if broken is None:broken=()
        def dfs(v,prev,mask,path):
            if v==end:
                if (mask&mandatory)==mandatory and (not broken or mask==(1<<n)-1):
                    # verify earlier visits to marked endpoint respected its mark
                    if end in broken or end not in force or force[end]==prev:yield path
                return
            dest=[force[v]] if v in force and v not in broken and force[v]!=prev else adj[v]
            for w in dest:
                if mask&(1<<w):continue
                if v in broken and w in broken:continue
                if w in force and w not in broken and force[w]!=v and (mask&(1<<force[w])):continue
                yield from dfs(w,v,mask|(1<<w),path+(w,))
        yield from dfs(0,-1,1,(0,))
    st=list(paths(8,None))
    if len(st)!=1 or len(st[0])!=n:return None
    used={tuple(sorted((v,w))) for v,w in zip(st[0],st[0][1:])}
    if len({v for a,b in Y if tuple(sorted((a,b))) not in used for v in (a,b)})<n:return None
    for e in M:
        for v in e:
            if next(paths(v,e),None):return None
    # Exclude 45 and require the other marks and all vertices.
    # Here neither old end of 45 is forced, so explicitly remove the edge.
    adj[4].remove(5)
    adj[5].remove(4)
    del force[4],force[5]
    alternatives=[v for v in paths(8,None) if len(v)==n]
    assert alternatives==[tuple(second)]
    return st[0]


def edge(a,b):return tuple(sorted((a,b)))


def make(k1,k6):
    path=list(range(9))
    second=[0,1,4,3,2,5,6,7,8]
    marked={(2,3),(4,5),(7,8)}
    Y={(0,1),(1,2),(3,4),(5,6),(6,7),(0,6),(1,4),(2,5),(3,8),(4,7)}
    n=9
    for v in [1]*k1+[6]*k6:
        a,b,c,d=range(n,n+4)
        n+=4
        idx=path.index(v)
        p=path[idx+1] if v==1 else path[idx-1]
        q,={w for e in Y if v in e for w in e if w not in (0,v,p)}
        Y.remove(edge(p,v));Y.remove(edge(q,v))
        for u,w in zip([p,a,b,v,c,d],[a,b,v,c,d,q]):Y.add(edge(u,w))
        marked|={(a,c),(b,d)}
        for route in (path,second):
            i=route.index(v)
            before,after=route[i-1],route[i+1]
            order={(0,p):[v,b,d,c,a],(0,q):[v,c,a,b,d],(p,q):[a,c,v,b,d]}
            if (before,after) in order:route[i:i+1]=order[before,after]
            else:route[i:i+1]=order[after,before][::-1]
    return n,path,second,sorted(Y),sorted(marked)


def verify(k):
    k1=k//2;k6=k-k1
    g=5+2*k
    n,path,second,Y,M=make(k1,k6)
    assert path[0]==0 and path[-1]==8
    if k1:
        assert edge(path[2],path[3]) in M
    assert len(M)==3+2*k and set(path)==set(second)==set(range(n))
    adj=[set() for _ in range(n)]
    for a,b in Y:adj[a].add(b);adj[b].add(a)
    assert girth(adj)==g
    work=deque([4])
    dist={4:0}
    while work:
        v=work.popleft()
        for w in adj[v]:
            if w not in dist:
                dist[w]=dist[v]+1
                work.append(w)
    assert dist[5]==min(3+4*k1,3+4*k6,4+2*k)>=g-4
    base={edge(a,b) for a,b in zip(path,path[1:])}
    witness={edge(a,b) for a,b in zip(second,second[1:])}
    assert set(M)<=base<=set(M)|set(Y)
    assert witness<=set(M)|set(Y) and set(M)-witness=={(4,5)}
    chords={edge(path.index(a),path.index(b)) for a,b in set(Y)-base}
    def crosses(e,f):
        a,b=e;c,d=f
        return a<c<b<d or c<a<d<b
    todo=set(chords)
    work=[todo.pop()]
    while work:
        e=work.pop()
        more={f for f in todo if crosses(e,f)}
        todo-=more
        work.extend(more)
    assert not todo
    for u,v in M:
        i,j=edge(path.index(u),path.index(v))
        assert j==i+1 and any(a<=i<j<=b for a,b in chords)
    if k<=8:
        assert tests(n,Y,M,second)==tuple(path)
    print('k1',k1,'k6',k6,'girth',g,'distance 4 to 5',dist[5],
          'crossing chords',len(chords),'marked paths checked',k<=8,flush=True)


if __name__=='__main__':
    for k in list(range(13))+[20,25,50,100]:verify(k)
