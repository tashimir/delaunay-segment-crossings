# Trigonometric parametrization of the two-component analytic link.
import numpy as np
a,b=np.sqrt(14/15),1/np.sqrt(15)
def orbit(u,rear=False):
    z=a*np.exp(1j*u); t=b*np.exp(2j*u)
    if rear:z*=((1+3j)/4);t*=((-4+3j)/2)
    return np.stack([z.real,z.imag,t.imag],axis=-1)/(1-t.real)[...,None]
