"""Exhaustive and direct-trace checks for the midpoint overlap bounds.
Python >=3.10, NumPy. No external inputs. Run python -B tilt.py.
"""
from math import exp, sqrt, asinh, acosh, log, tanh, atanh, sinh, cosh
from itertools import product
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np


def annihilate(i, n):
    out = np.zeros((1 << n, 1 << n))
    for s in range(1 << n):
        if (s >> i) & 1:
            out[s ^ (1 << i), s] = (-1)**(s % (1 << i)).bit_count()
    return out


def check(A, h, d, g):
    q = exp(-d*g/2)
    lam = acosh(1/q)
    p = tanh(lam)
    dim = 2**A
    c = np.array([annihilate(i, A) for i in range(A)])
    num = np.array([np.diag(ci.T @ ci) for ci in c])
    levels = np.linspace(.11, -.31, A)
    hop = np.array([[0., -1., .63], [-1., 0., -.89], [.63, -.89, 0.]])[:A, :A]
    one = sum((hop[i,j] + (i==j)*levels[i])*(c[i].T @ c[j])
              for i in range(A) for j in range(A))
    e, U = np.linalg.eigh(one)
    K = (U*np.exp(-d*e)) @ U.T
    # Full fermionic Fock trace including inter-spin signs.
    allc = [annihilate(i, 2*A) for i in range(2*A)]
    B = sum(allc[A+i] @ allc[i] for i in range(A))/sqrt(A)
    onsite = np.sum((num[:, :, None]-num[:, None, :])**2, axis=0)
    S = np.kron(K,K)*np.exp(-d*g/2*onsite.ravel())
    half = np.linalg.matrix_power(S, h)
    Z = np.trace(half @ half)
    P = np.trace(half @ B @ half @ B.T)/Z

    def propagate(signs, strength):
        R = np.eye(dim)
        for s in signs:
            R = (K*np.exp(strength*(s @ num))) @ R
        return R

    def weights(signs, strength):
        R1 = propagate(signs[:h], strength)
        R2 = propagate(signs[h:], strength)
        a = np.trace(R2 @ R1)
        M = np.sum(np.einsum('ixy,jxy->ij', R2 @ c @ R1, c)**2)/A
        r = q**(2*h*A)*np.exp(-strength*signs.sum())
        return np.array([r*a*a, r*M])

    N = 2*h*A
    values = []
    for row in product([-1.,1.], repeat=N):
        signs = np.array(row).reshape(2*h,A)
        values.append((signs[:h].sum()-signs[h:].sum(),*weights(signs,lam)))
    x,w0,w1 = np.array(values).T
    np.testing.assert_allclose([w0.mean(), w1.mean()], [Z,P*Z], rtol=2.e-12)
    p0, p1 = w0/w0.sum(), w1/w1.sum()
    np.testing.assert_allclose([p0@x,p1@x], [0., 2*h*p], atol=5.e-12)
    def C(z):
        return (sqrt(1+(q*sinh(z))**2)+q*cosh(z))/(1+q)
    def b(z):
        return atanh(p*tanh(z))
    zs = asinh(p/(q*sqrt(A*A-p*p)))
    if not p*zs-A*log(C(zs))>0:
        raise ValueError('rate sign')
    for z in [-1.,-.13,.1,.3,.8,1.4,zs]:
        if (p0@np.exp(z*x) > (1+1e-12)*C(z)**N or
            p1@np.exp(-z*x) > (1+1e-12)*C(z)**N*exp(-2*h*b(z))):
            raise ValueError(('tilt inequality',A,z))
        for t in [.125,.5,.9,.999]:
            G = A*((1-t)*log(C(t*z))+t*log(C((1-t)*z)))-t*b((1-t)*z)
            if np.sum(p0**(1-t)*p1**t) > exp(2*h*G)*(1+1e-12):
                raise ValueError(('moment inequality',A,z,t))
    # Difference of half means at fixed orthogonal Gaussian field.
    delta = sqrt(2*h*d*g/A)
    unit = np.repeat([1.,-1.],h*A)/sqrt(N)
    orth = np.sin(np.arange(N))
    orth -= (unit @ orth)*unit
    base = weights(orth.reshape(2*h,A), sqrt(d*g))
    for y in [-2.7,-.7,.1,1.,2.]:
        moved = weights((orth+y*unit).reshape(2*h,A), sqrt(d*g))
        np.testing.assert_allclose(moved/base, [1.,exp(delta*y)], rtol=5.e-12)
    F = np.sqrt(p0*p1).sum()
    print(f'A={A} fields={len(x)} P={P:.10f} F={F:.10f} I/d={(p*zs-A*log(C(zs)))/d:.10f}')


if __name__ == '__main__':
    for case in [(1,4,.25,5.),(2,3,.17,8.),(3,2,.31,4.)]:
        check(*case)
