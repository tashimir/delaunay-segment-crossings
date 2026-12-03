# Surface-area sampling for the two query directions on the torus.
import numpy as np
def torus(n,seed):
    rng=np.random.default_rng(seed)
    p=np.empty((n,3))
    i=0
    while i<n:
        r=rng.random((min(max(n,256),8192),3))
        t=2*np.pi*r[:,0]
        rad=2+.5*np.cos(t)
        a=2*np.pi*r[:,1]
        mask=2.5*r[:,2]<rad
        new=np.stack([rad*np.cos(a),rad*np.sin(a),.5*np.sin(t)],axis=1)[mask][:n-i]
        p[i:i+len(new)]=new
        i+=len(new)
    return p
