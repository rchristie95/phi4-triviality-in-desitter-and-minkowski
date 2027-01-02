"""Draws the figures of the main text. Needs numpy, scipy, mpmath, matplotlib and LaTeX."""
from multiprocessing import Pool
import numpy as np, matplotlib as mpl
mpl.use('pdf')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle
from scipy.special import eval_legendre, eval_gegenbauer, sph_harm_y, gamma
import mpmath as mp
mpl.rcParams.update({'text.usetex': True, 'font.family': 'serif', 'font.size': 10, 'axes.labelsize': 11,
    'text.latex.preamble': r'\usepackage{amsmath,amssymb}', 'legend.fontsize': 8.5, 'legend.frameon': False,
    'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'lines.linewidth': 1.7,
    'savefig.bbox': 'tight', 'savefig.pad_inches': .03})
C = ['#257de0', '#f47230', '#00b894', '#f2a600', '#6a4ce2']
GREY = '#666666'
W = 6.3
def panel(ax, s, x=-.02, y=1.04): ax.text(x, y, s, transform=ax.transAxes, ha='right', va='bottom')
def save(f, n): f.savefig(n + '.pdf'); plt.close(f)
sim = np.load('simulations.npz')

# 1. snapshots of the lattice field
def snapshots():
    f, ax = plt.subplots(1, 3, figsize=(W, 2.25))
    for a, p, t, l in zip(ax, sim['pics'], [r'weak attraction, $J<J_c$', r'critical point, $J=J_c$', r'strong attraction, $J>J_c$'], 'abc'):
        a.imshow(p, cmap=mpl.colors.ListedColormap(['#440154', '#fde725']), interpolation='nearest')
        a.set_xticks([]); a.set_yticks([]); a.set_title(f'({l}) ' + t, fontsize=10)
        for s in a.spines.values(): s.set_visible(True)
    save(f, 'snapshots')

# 2. paths that meet
def paths():
    def bridge(n, y0, y1, rng):
        p = [(0, y0)]
        while True:
            p = [(0, y0)]; x, y = p[0]
            for _ in range(6*n):
                r = rng.random()
                if r < .34: x += 1
                elif r < .5: x = max(0, x-1)
                elif r < .75: y = min(n, y+1)
                else: y = max(0, y-1)
                p.append((x, y))
                if x == n: break
            if x == n and abs(y-y1) <= max(1, n//10): return p
    def common(a, b): return set(a) & set(b)
    f, ax = plt.subplots(1, 3, figsize=(W, 2.15), gridspec_kw=dict(width_ratios=[1, 1, 1.25], wspace=.12))
    for a, n, want, seed, l in ((ax[0], 8, True, 5, 'a'), (ax[1], 32, False, 11, 'b')):
        rng = np.random.default_rng(seed)
        while True:
            p, q = bridge(n, n//4, n//5, rng), bridge(n, 3*n//4, 4*n//5, rng)
            c = common(p, q)
            if (want and len(c) == 1) or (not want and not c): break
        for k in range(n+1):
            a.plot([0, 1], [k/n]*2, color='.85', lw=.4, zorder=0); a.plot([k/n]*2, [0, 1], color='.85', lw=.4, zorder=0)
        for r, col in ((p, C[0]), (q, C[1])):
            r = np.array(r)/n; a.plot(r[:, 0], r[:, 1], color=col, lw=2 if want else 1.2, solid_joinstyle='round')
        for x, y in c: a.plot(x/n, y/n, 'o', ms=8, mfc='none', mec='k', mew=1.4)
        a.set_aspect('equal'); a.axis('off')
        a.set_title(f'({l}) ' + ('coarse lattice' if want else 'fine lattice'), fontsize=10)
    a = ax[2]; b_ = a.get_position(); a.set_position([b_.x0+.085, b_.y0+.06, b_.width-.085, b_.height-.1]); R = sim['Rs']
    for d, col, dy in ((2, C[2], 0), (3, C[3], 0), (4, C[0], 0), (5, C[1], 0)):
        P = sim['hit'][d]/sim['tot'][d]; e = np.sqrt(P*(1-P)/sim['tot'][d])
        a.errorbar(R, P, e, color=col, marker='o', ms=4, lw=1.5)
        a.text(R[-1]*1.15, P[-1], f'$d={d}$', va='center', fontsize=9)
    a.set_xscale('log', base=2); a.set_yscale('log'); a.set_xlim(3.4, 130); a.set_xlabel(r'distance / spacing'); a.set_ylabel('chance to meet', labelpad=1)
    a.set_xticks(R); a.set_xticklabels([str(r) for r in R]); a.minorticks_off(); a.set_title('(c) simulated walks', fontsize=10)
    save(f, 'paths')

# 3. three maps
def maps():
    f, ax = plt.subplots(1, 3, figsize=(W, 2.35), gridspec_kw=dict(wspace=.1))
    def grid(a, n=12):
        for k in range(n+1):
            a.plot([-1, 1], [-1+2*k/n]*2, color='w', lw=.25, alpha=.55); a.plot([-1+2*k/n]*2, [-1, 1], color='w', lw=.25, alpha=.55)
    g = np.linspace(-1, 1, 300); X, Y = np.meshgrid(g, g); s = 1.6
    maps = [np.ones_like(X), 2/(1+s*s*(X**2+Y**2)), 1/(1.05*(Y+1)+.08)]
    ext = dict(extent=(-1, 1, -1, 1), origin='lower', cmap='viridis', vmin=np.log(.15), vmax=np.log(9))
    for a, m, t in zip(ax, maps, [r'(a) flat space $\mathbb R^4$', r'(b) sphere $S^4$', r'(c) hyperbolic space $\mathbb H^4$']):
        im = a.imshow(np.log(m), **ext); grid(a); a.set_xticks([]); a.set_yticks([]); a.set_title(t, fontsize=10)
    def disc(a, x, y, r): a.add_patch(Circle((x, y), r, fill=False, ec='w', lw=1.3))
    for x in (-.6, 0, .6):
        for y in (-.6, 0, .6): disc(ax[0], x, y, .17)
        # sphere: radius = r0/Omega
    for x in (-.66, -.0, .66):
        for y in (-.66, 0, .66):
            disc(ax[1], x, y, .09*(1+s*s*(x*x+y*y)))
    z = 1.0
    for k, n in ((0, 3), (1, 6), (2, 12), (3, 24), (4, 48)):
        zz = (2.0/2**k)*.72; r = .62/2**k/2*1.02
        for i in range(n): disc(ax[2], -1+(2*i+1)/n, -1+zz, r)
    ax[2].plot([-1, 1], [-1, -1], color='k', lw=3, clip_on=False); ax[2].set_xlabel('boundary at infinity', fontsize=9)
    ax[2].set_xlim(-1, 1); ax[2].set_ylim(-1, 1)
    cb = f.colorbar(im, ax=ax, fraction=.022, pad=.015); cb.set_ticks(np.log([.2, 1, 5])); cb.set_ticklabels(['0.2', '1', '5']); cb.set_label(r'scale factor $\Omega$')
    save(f, 'maps')

# 4. mirrors, and how the lattice becomes round
def mirrors():
    n = 64; k = 2*np.pi*np.fft.fftfreq(n); h = 2*np.sin(k/2)
    K = sum(np.meshgrid(h**2, h**2, h**2, h**2, indexing='ij')); K[0, 0, 0, 0] = np.inf
    G = np.fft.ifftn(1/K).real[:, :, 0, 0]; G = np.fft.fftshift(G)
    r2 = np.add.outer((np.arange(n)-n//2)**2, (np.arange(n)-n//2)**2)
    f, ax = plt.subplots(1, 3, figsize=(W, 2.2), gridspec_kw=dict(wspace=.3))
    a = ax[0]
    for k_ in range(-3, 4):
        a.plot([-3, 3], [k_]*2, color='.8', lw=.6); a.plot([k_]*2, [-3, 3], color='.8', lw=.6)
    a.plot([-3.3, 3.3], [0, 0], color=C[0]); a.plot([0, 0], [-3.3, 3.3], color=C[0])
    a.plot([-3.1, 3.1], [-3.1, 3.1], color=C[1]); a.plot([-3.1, 3.1], [3.1, -3.1], color=C[1])
    a.set_aspect('equal'); a.axis('off'); a.set_title('(a) mirrors', fontsize=10)
    c = n//2
    for a, w, l, t in ((ax[1], 2, 'b', 'a few spacings'), (ax[2], 12, 'c', 'many spacings')):
        from scipy.ndimage import zoom
        sub = G[c-w-1:c+w+2, c-w-1:c+w+2]; x = np.arange(-w-1, w+2)
        lev = [G[c+j, c] for j in (range(w, 0, -1) if w < 5 else range(w, 1, -2))]
        lev = sorted(set(lev))
        a.contourf(x, x, np.log(sub), 40, cmap='viridis'); a.contour(x, x, sub, levels=lev, colors='w', linewidths=.9)
        a.set_xlim(-w, w); a.set_ylim(-w, w); a.set_aspect('equal'); a.set_title(f'({l}) {t}', fontsize=10); a.tick_params(labelsize=8)
    save(f, 'mirrors')

# 5. a slice of the free field on S^4, exact covariance with a smooth cutoff
def sphere():
    V = 8*np.pi**2/3; Lmax = 48; tau = 7.0e-3
    xg, wg = np.polynomial.legendre.leggauss(160); LL = np.arange(Lmax+1)
    def cl(M2, drop=False):
        cov = sum(np.exp(-tau*L*(L+3))/(L*(L+3)+M2)*(2*L+3)/3*eval_gegenbauer(L, 1.5, xg)/V for L in LL)
        return np.array([2*np.pi*(wg*cov*eval_legendre(l, xg)).sum() for l in LL])
    rng = np.random.default_rng(4); th = np.linspace(0, np.pi, 181); ph = np.linspace(-np.pi, np.pi, 361)
    TH, PH = np.meshgrid(th, ph, indexing='ij')
    Yt = {(l, m): sph_harm_y(l, m, th, 0).real for l in LL for m in range(l+1)}
    ph_ = [np.exp(1j*m*ph) for m in LL]
    al = [[rng.normal(size=2) for m in range(l+1)] for l in LL]; al[0][0] = np.array([1.35, 0])
    def field(M2):
        c = np.maximum(cl(M2), 0); F = np.zeros_like(TH)
        for l in LL:
            for m in range(l+1):
                Y = np.outer(Yt[l, m], ph_[m])
                F += np.sqrt(c[l])*(al[l][m][0]*Y.real if m == 0 else np.sqrt(2)*(al[l][m][0]*Y.real + al[l][m][1]*Y.imag))
        return F
    Fs = [field(M2) for M2 in (10, 2, .02)]
    f = plt.figure(figsize=(W, 1.6)); vm = 2
    for i, (F, t) in enumerate(zip(Fs, ('10', '2', '0.02'))):
        a = f.add_axes([.305*i, .0, .29, .86], projection='mollweide')
        im = a.pcolormesh(PH, np.pi/2-TH, F, cmap='viridis', vmin=-vm, vmax=vm, rasterized=True, shading='auto')
        a.set_xticks([]); a.set_yticks([]); a.set_title(f'({"abc"[i]}) $M^2={t}$', fontsize=10)
    cb = f.colorbar(im, cax=f.add_axes([.925, .1, .014, .66])); cb.set_label(r'$\Phi$')
    f.savefig('sphere.pdf', dpi=300); plt.close(f)

# 6. quartic law
def quartic():
    f, ax = plt.subplots(1, 3, figsize=(W, 2.15), gridspec_kw=dict(wspace=.5, width_ratios=[1, 1, 1.2]))
    s = np.linspace(-2.2, 2.2, 600)
    def dens(b): p = np.exp(-s**4-b*s**2); return p/np.trapezoid(p, s)
    for b, col in ((2, C[2]), (0, C[1]), (-3, C[0])):
        ax[0].plot(s, s**4+b*s**2, color=col); ax[1].plot(s, dens(b), color=col, label=f'$b={b}$')
    v = np.trapezoid(s**2*dens(0), s); ax[1].plot(s, np.exp(-s**2/2/v)/np.sqrt(2*np.pi*v), color=GREY, ls='--', lw=1.1, label='Gaussian')
    ax[0].set_ylim(-3, 6); ax[0].set_ylabel(r'$s^4+bs^2$', labelpad=1); ax[1].set_ylabel('probability density', labelpad=2); ax[1].set_ylim(0, 1.0)
    ax[1].legend(loc='upper center', ncol=2, handlelength=1.1, columnspacing=.7, fontsize=7, borderaxespad=0, bbox_to_anchor=(.5, 1.04))
    bs = np.linspace(-5, 4, 200); im = ax[2].imshow(np.array([dens(b) for b in bs]).T, aspect='auto', origin='lower', extent=(bs[0], bs[-1], s[0], s[-1]), cmap='viridis')
    ax[2].invert_xaxis(); ax[2].set_xlabel('$b$'); ax[2].set_ylabel('$s$', labelpad=-2); f.colorbar(im, ax=ax[2], pad=.03)
    for a, l in zip(ax, 'abc'): a.set_title(f'({l})', fontsize=10)
    ax[0].set_xlabel('$s$'); ax[1].set_xlabel('$s$')
    save(f, 'quartic')

# 7. renormalisation, one-loop formulas
def renormalisation():
    q = 9/(2*np.pi**2)
    f, ax = plt.subplots(1, 3, figsize=(W, 2.3), gridspec_kw=dict(wspace=.52))
    L = np.logspace(-1, 4, 300)
    for kap, col in ((.3, C[1]), (.03, C[0]), (.003, C[2])):
        ax[0].plot(L, kap/(1+q*kap*L), color=col, label=rf'$\kappa={kap}$')
    ax[0].plot(L[170:], 1/(q*L[170:]), color='k', ls=':', lw=1.1); ax[0].set_xscale('log'); ax[0].set_yscale('log'); ax[0].set_ylim(5e-5, 1)
    ax[0].set_xlabel(r'$\log\frac1a$'); ax[0].set_ylabel(r'effective coupling', labelpad=1); ax[0].legend(loc='lower left', handlelength=1.2)
    kap = .1; fac = lambda L: (1+q*kap*L)**(-1/3)
    for Mb, col in ((6, C[1]), (4, C[3]), (2, GREY), (1, C[2]), (0, C[0])):
        ax[1].plot(L, 2-(2-Mb)*fac(L), color=col); ax[1].text(.085, 2-(2-Mb)*fac(.1), f'${Mb}$', ha='right', va='center', fontsize=8.5)
    ax[1].set_xscale('log'); ax[1].set_xlabel(r'$\log\frac1a$'); ax[1].set_ylabel(r'$M^2$ at fixed $M_b^2$', labelpad=9); ax[1].set_yticks([]); ax[1].set_xlim(.1, 1e4)
    Mb = np.linspace(-12, 8, 50)
    for L0, col, in ((10, '#9ec5f4'), (1e3, '#4a96e8'), (1e6, '#12407a')):
        y = 2-(2-Mb)*fac(L0); k_ = y > 0; ax[2].plot(Mb[k_], y[k_], color=col, label=rf'$\log\frac1a=10^{int(np.log10(L0))}$')
    ax[2].plot(2, 2, 'o', color=C[1], ms=6, zorder=5); ax[2].set_xlabel('$M_b^2$'); ax[2].set_ylabel('$M^2$', labelpad=1); ax[2].set_ylim(0, 8.5); ax[2].legend(loc='upper left', handlelength=1, fontsize=7.5)
    for a, l in zip(ax, 'abc'): a.set_title(f'({l})', fontsize=10)
    save(f, 'renormalisation')

# 8. anti-de Sitter: exponents, soft wall
def ads():
    f, ax = plt.subplots(1, 2, figsize=(W, 2.45), gridspec_kw=dict(wspace=.28))
    a = ax[0]; M = np.linspace(-2.25, 1.2, 400); rt = np.sqrt(np.maximum(M+2.25, 0))
    a.axvspan(-2.6, -2.25, color='#ec4647', alpha=.16, lw=0); a.axvspan(-2.25, -2, color='#f2a600', alpha=.25, lw=0); a.axvspan(-2, 1.2, color='#257de0', alpha=.1, lw=0)
    a.plot(M, 1.5+rt, color=C[0]); k_ = M < -1.25; a.plot(M[k_], 1.5-rt[k_], color=C[0], ls='--')
    a.plot(-2, 2, 'o', color=C[1], ms=6.5, zorder=5); a.annotate(r'$\Delta=2$', (-2, 2), (-1.45, 1.55), arrowprops=dict(arrowstyle='-', lw=.6), fontsize=9)
    a.set_xlim(-2.6, 1.2); a.set_ylim(.4, 3.6); a.set_xlabel('$M^2$ (curve), $M_b^2$ (colours)'); a.set_ylabel(r'decay exponent $\Delta$')
    a.text(-2.425, 3.5, 'unstable', rotation=90, va='top', ha='center', fontsize=8); a.text(-2.125, 3.5, 'window', rotation=90, va='top', ha='center', fontsize=8); a.text(-.3, 3.35, 'all limits Gaussian', ha='center', fontsize=8.5)
    a = ax[1]; z = np.linspace(-1.2, 3, 500); z0 = 1; k = 1.
    for m, col in ((0, '#9ec5f4'), (3, '#4a96e8'), (30, '#1f66b8'), (1000, '#12407a')):
        qq = np.sqrt(k*k+m); Rr = (k-qq)/(k+qq)
        g_ = np.where(z > 0, (np.exp(-k*abs(z-z0))+Rr*np.exp(-k*(z+z0)))/(2*k), np.exp(np.minimum(z, 0)*qq)*np.exp(-k*z0)/(k+qq))
        a.plot(z, g_, color=col, label=f'$m={m}$')
    a.plot(z[z > 0], (np.exp(-abs(z-z0))-np.exp(-(z+z0)))[z > 0]/2, color=C[1], ls='--', lw=1.4, label='hard wall')
    a.axvspan(-1.2, 0, color='.9', lw=0); a.text(-.6, .43, 'extra\nmass $m$', ha='center', fontsize=8); a.set_ylim(0, .52); a.set_xlim(-1.2, 3)
    a.set_xlabel('$z$'); a.set_ylabel('correlation with $z=1$'); a.legend(loc='upper right', fontsize=7.8, handlelength=1.3)
    ax[0].set_title('(a)', fontsize=10); ax[1].set_title('(b)', fontsize=10)
    save(f, 'ads')

# 9. real time
def realtime():
    f, ax = plt.subplots(1, 3, figsize=(W, 2.35), gridspec_kw=dict(wspace=.5, width_ratios=[1, 1.15, .75]))
    a = ax[0]; u = np.linspace(-1.6, 1.6, 200)
    for v in np.linspace(-1, 1, 9): a.plot(v*np.cosh(u), np.sinh(u), color='.72', lw=.6)
    for t in np.linspace(-1.5, 1.5, 9):
        p = np.linspace(0, 2*np.pi, 100); rr = np.cosh(t); a.plot(rr*np.cos(p), np.sinh(t)+.13*rr*np.sin(p), color='.72', lw=.5)
    a.plot(np.cosh(u), np.sinh(u), color=C[1], lw=2.2); a.plot(-np.cosh(u), np.sinh(u), color='.4', lw=.9)
    a.text(1.75, 0, 'observer', rotation=90, ha='center', va='center', fontsize=8.5, color='k')
    a.annotate('', (-3.0, 1.8), (-3.0, -1.8), arrowprops=dict(arrowstyle='->', lw=.8)); a.text(-3.25, 0, 'time', rotation=90, va='center', ha='right', fontsize=8.5); a.axis('off')
    a = ax[1]; t = np.linspace(1, 9, 120)
    def GW(M2, t):
        r = mp.sqrt(mp.mpf(9)/4-M2); hp, hm = 1.5+r, 1.5-r
        return abs(mp.gamma(hp)*mp.gamma(hm)/(16*mp.pi**2)*mp.hyp2f1(hp, hm, 2, (1+mp.cosh(t))/2+mp.mpc(0, 1e-12)))
    for M2, col in ((.2, C[0]), (1, C[2]), (2, C[3]), (6, C[1])):
        a.plot(t, [float(GW(mp.mpf(str(M2)), x)) for x in t], color=col, label=f'$M^2={M2}$')
    a.set_yscale('log'); a.set_ylim(1e-7, 1); a.set_xlabel('time of the observer'); a.set_ylabel(r'$|\langle\Phi(t)\Phi(0)\rangle|$', labelpad=1); a.legend(loc='lower left', handlelength=1.1, fontsize=7.8, labelspacing=.25)
    a = ax[2]
    for E in (0, 2, 3, 4, 5, 6): a.plot([0, 1], [E, E], color=C[0] if E else 'k', lw=2); a.text(1.08, E, str(E), va='center', fontsize=9)
    a.plot([0, 1], [1, 1], color='.6', lw=.8, ls=':'); a.text(.5, .17, 'vacuum', ha='center', fontsize=8.5); a.text(.5, 1.12, 'no state', ha='center', fontsize=8, color=GREY)
    a.set_xlim(-.05, 1.3); a.set_ylim(-.3, 6.6); a.set_xticks([]); a.spines['bottom'].set_visible(False); a.set_yticks([]); a.spines['left'].set_visible(False); a.set_ylabel('energy')
    for a, l in zip(ax, ('(a) de Sitter space', '(b) decay', '(c) anti-de Sitter')): a.set_title(l, fontsize=10)
    save(f, 'realtime')

def run(f): globals()[f]()

if __name__ == '__main__':
    with Pool(4) as p: p.map(run, ['snapshots', 'paths', 'maps', 'mirrors', 'sphere', 'quartic', 'renormalisation', 'ads', 'realtime'], chunksize=1)
