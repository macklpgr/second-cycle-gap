"""Write the main GKN family in Hamiltonian order. Requires only Python 3.

python3 -B family.py 3 > example.edges
python3 -B family.py 4 --order 190 > padded.edges
Use --check to validate incidence counts and the explicit longest alternative.
"""
from argparse import ArgumentParser
from collections import Counter


def edge(a,b):
    return (min(a,b),max(a,b))


def circuit(vs):
    return {edge(a,b) for a,b in zip(vs,vs[1:]+vs[:1])}


def make(r,order=None):
    if r < 2:
        raise ValueError('r must be at least 2')
    n=6*r*r+19*r
    if order is None:
        order=n
    if order<n:
        raise ValueError('order below construction threshold')
    # Build a list of labels before assigning numbers. The label of every
    # vertex in a piece records its assigned junction j and side.
    labels=[]
    for i in range(r):
        labels.append(('q',i))
        for s in [0,1]:
            j=(i+s)%r
            path=[]
            for u in range(9):
                path.append((j,s,u))
                if u in (2,4,7):
                    k=r+((order-n) if (j,s,u)==(0,0,2) else 0)
                    path.extend((j,s,u,a) for a in range(k))
            labels.extend(path if s else reversed(path))
    ix={v:i for i,v in enumerate(labels)}
    assert len(ix)==len(labels)==order
    edges=circuit(list(range(order)))
    for j in range(r):
        for s in [0,1]:
            for a,b in [(0,6),(1,4),(2,5),(3,8),(4,7)]:
                edges.add(edge(ix[j,s,a],ix[j,s,b]))
    for p in labels:
        if len(p)==4:
            edges.add(edge(ix[p],ix['q',(p[0]+1)%r]))
    deg=Counter(v for e in edges for v in e)
    assert all(a<b for a,b in edges)
    assert min(deg[v] for v in range(order))==3
    assert len(edges)==order+2*r*(5+3*r)+(order-n)
    # Replace the second piece of the first pair, in forward order.
    j,s=1,1
    start,end=ix[j,s,0],ix[j,s,8]
    witness=list(range(start))
    witness.extend([start,ix[j,s,1],ix[j,s,4]])
    witness.extend(range(ix[j,s,3],ix[j,s,2]-1,-1))
    witness.extend(range(ix[j,s,5],order))
    assert len(set(witness))==len(witness)==order-r
    assert circuit(witness)<edges and end in witness
    return order,edges,witness


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('r',type=int)
    ap.add_argument('--order',type=int)
    ap.add_argument('--check',action='store_true')
    a=ap.parse_args()
    n,edges,other=make(a.r,a.order)
    if a.check:
        print('order',n,'edges',len(edges),'alternate length',len(other))
    else:
        print(n,len(edges))
        for u,v in sorted(edges):
            print(u,v)
