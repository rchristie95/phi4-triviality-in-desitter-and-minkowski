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
    """Swendsen-Wang cluster updates on a periodic L^4 lattice; returns a slice and the history of |m|."""
    J, L, sweeps, seed = args
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import connected_components
    rng = np.random.default_rng(seed)
    N = L**4; idx = np.arange(N).reshape((L,)*4)
    nb = [np.roll(idx, -1, k).ravel() for k in range(4)]
    s = rng.integers(0, 2, N).astype(np.int8)*2 - 1
    p = 1 - np.exp(-2*J); hist = []
    for _ in range(sweeps):
        a = []; b = []
        for n in nb:
            k = np.flatnonzero((s == s[n]) & (rng.random(N, np.float32) < p)); a.append(k); b.append(n[k])
        a = np.concatenate(a); b = np.concatenate(b)
        c, lab = connected_components(coo_matrix((np.ones(a.size, np.int8), (a, b)), shape=(N, N)), directed=False)
        s = (rng.integers(0, 2, c).astype(np.int8)*2 - 1)[lab]; hist.append(abs(s.mean()))
    return s.reshape((L,)*4)[:, :, 0, 0]*(1 if J < .15 or s.mean() > 0 else -1), np.array(hist)

if __name__ == '__main__':
    Rs = [4, 8, 16, 32, 64]
    jobs = [(d, R, {4: 1500, 8: 1500, 16: 1500, 32: 800, 64: 250}[R], 1000*d + 10*R + k)
            for d in (2, 3, 4, 5) for R in Rs for k in range({2: 8, 3: 8, 4: 24, 5: 40}[d])]
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(meet, jobs[::-1]))
        pics = list(ex.map(ising, [(.11, 32, 60, 1), (.149694, 32, 150, 2), (.160, 32, 60, 3)]))
    hit = np.zeros((6, len(Rs))); tot = hit.copy()
    for d, R, h, n in res:
        hit[d, Rs.index(R)] += h; tot[d, Rs.index(R)] += n
    np.savez_compressed('simulations.npz', Rs=Rs, hit=hit, tot=tot, pics=np.array([p for p, _ in pics]), mcrit=pics[1][1])
    for d in (2, 3, 4, 5): print(d, np.round(hit[d]/tot[d], 4))
    print([p.mean() for p, _ in pics], [h[-20:].mean() for _, h in pics], pics[1][1][::15])
