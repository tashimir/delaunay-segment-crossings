# Induced-volume sampling of five spherical components and the unit ball in ten dimensions.
import numpy as np
B=2.0

R=0.5

EPS=0.01

M=5

def frames(d,l):
    assert d==10 and 4<=l<=9
    w=np.eye(d)[0]
    helm=np.zeros((M,M-1))
    for j in range(1,M):
        denom=np.sqrt(j*(j+1))
        helm[:j,j-1]=1/denom
        helm[j,j-1]=-j/denom
    for i in range(M):
        b=np.zeros(d); b[1:M]=helm[i]*np.sqrt(M/(M-1))
        inds=[M+(i*(l-1)+j)%(d-M) for j in range(min(d-M,l-1))]

        ortho=[]
        for axis in np.eye(d)[1:M]:
            v=axis-b*np.dot(b,axis)
            for n in ortho:v-=n*np.dot(n,v)
            norm=np.linalg.norm(v)
            if norm>1e-8:ortho.append(v/norm)
        assert len(ortho)==M-2
        e=max(0,l-1-len(inds))
        F=np.column_stack([w,b,*np.eye(d)[inds],*ortho[:e]])
        cols=ortho[e:]+[np.eye(d)[j] for j in range(M,d) if j not in inds]
        N=np.column_stack(cols) if cols else np.empty((d,0))
        assert N.shape==(d,d-l-1)
        assert np.linalg.norm(N.T@F)<1e-10 and np.linalg.norm(N.T@N-np.eye(d-l-1))<1e-10
        yield b,F,N

def image_metric(z,b,F,N):
    a=z[:,0]; z2=np.sum(z[:,2:]**2,axis=1)
    if N.shape[1]==0:

        sc=np.array([R,R]+[R/2.]*(z.shape[1]-2))
        pts=B*b+(z*sc[None,:])@F.T
        return pts,np.broadcast_to(np.diag(sc**2),(len(z),len(sc),len(sc)))
    j=np.arange(1,N.shape[1]+1)
    p=a[:,None]**j
    pts=B*b+R*(z@F.T)+EPS*((z2[:,None]*p)@N.T)
    D=np.zeros((len(z),len(j),z.shape[1]))
    D[:,:,0]=EPS*z2[:,None]*j*a[:,None]**(j-1)
    D[:,:,2:]=2*EPS*p[:,:,None]*z[:,None,2:]
    return pts,R**2*np.eye(z.shape[1])[None,:,:]+D.transpose(0,2,1)@D

def sample(l,d,n,seed):
    components=list(frames(d,l))
    rng=np.random.Generator(np.random.PCG64(seed))
    out=np.empty((n,d));at=0
    bound=.3**(l/2)
    batch=min(8192,max(256,n))
    while at<n:
        z=rng.standard_normal((batch,l+1))
        z/=np.linalg.norm(z,axis=1)[:,None]
        choice=rng.integers(0,M,size=batch)
        points=np.empty((batch,d)); J=np.empty(batch)
        for k,(b,F,N) in enumerate(components):
            ix=np.flatnonzero(choice==k)
            u=z[ix]
            points[ix],G=image_metric(u,b,F,N)
            J[ix]=np.sqrt(np.linalg.det(G)*np.sum(u*np.linalg.solve(G,u[:,:,None])[:,:,0],axis=1))
        assert np.all(np.isfinite(J)&(J>0)&(J<=bound))
        p=points[bound*rng.random(batch)<J]; take=min(n-at,len(p))
        out[at:at+take]=p[:take];at+=take
    return np.ascontiguousarray(out,dtype='<f8')

def ball10(n,seed):
    rng=np.random.Generator(np.random.PCG64(seed))
    p=rng.standard_normal((n,10))
    p/=np.linalg.norm(p,axis=1)[:,None]
    return np.ascontiguousarray(p*rng.random(n)[:,None]**(1./10),dtype='<f8')
