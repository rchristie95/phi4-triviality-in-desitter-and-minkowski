"""Simulations behind two figures of the paper: random walks that meet, and a 4d Ising model.
Run once; the results are stored in simulations.npz and read by make_figures.py."""
import numpy as np
from concurrent.futures import ProcessPoolExecutor

def meet(args):
    d, R, n, seed = args
    rng = np.random.default_rng(seed)
    T = 2*R*R
    hits = 0
    for _ in range(n):
        keys = []
        for w in range(2):
            ax = rng.integers(0, d, T); sg = 2*rng.integers(0, 2, T) - 1
            p = np.zeros((T+1, d), np.int64)
            p[np.arange(1, T+1), ax] = sg
            p = p.cumsum(0); p[:, 0] += w*R
            keys.append(((p + 4096) * (8192 ** np.arange(d, dtype=np.int64)[None] if d < 5 else
                        4096 ** np.arange(d, dtype=np.int64)[None])).sum(1) if d < 5 else
                        np.ascontiguousarray(p.astype(np.int16)).view('V10').ravel())
        a, b = (np.unique(k) for k in keys)
        hits += np.intersect1d(a, b, assume_unique=True).size > 0
    return d, R, hits, n

def ising(args):
    J, L, sweeps, seed = args
    rng = np.random.default_rng(seed)
    s = np.where(rng.random((L,)*4) < (1.0 if J > .15 else .5), 1, -1).astype(np.int8)
    g = np.indices((L,)*4).sum(0) % 2
    th = np.array([1/(1+np.exp(-2*J*h)) for h in range(-8, 9)], np.float32)
    for _ in range(sweeps):
        for c in (0, 1):
            h = sum(np.roll(s, e, k) for k in range(4) for e in (1, -1))
            new = np.where(rng.random(s.shape, np.float32) < th[h + 8], 1, -1).astype(np.int8)
            s = np.where(g == c, new, s)
    return s[:, :, 0, 0]

if __name__ == '__main__':
    Rs = [4, 8, 16, 32, 64]
    jobs = [(d, R, {4: 1500, 8: 1500, 16: 1500, 32: 800, 64: 250}[R], 1000*d + 10*R + k)
            for d in (2, 3, 4, 5) for R in Rs for k in range({2: 8, 3: 8, 4: 24, 5: 40}[d])]
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(meet, jobs[::-1]))
        pics = list(ex.map(ising, [(.135, 48, 120, 1), (.149694, 48, 400, 2), (.160, 48, 120, 3)]))
    hit = np.zeros((6, len(Rs))); tot = hit.copy()
    for d, R, h, n in res:
        hit[d, Rs.index(R)] += h; tot[d, Rs.index(R)] += n
    np.savez_compressed('simulations.npz', Rs=Rs, hit=hit, tot=tot, pics=np.array(pics))
    for d in (2, 3, 4, 5): print(d, np.round(hit[d]/tot[d], 4))
    print([p.mean() for p in pics])
