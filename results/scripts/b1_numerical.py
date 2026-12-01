"""B1: numerical check of Schur's comparison theorem and the MathOverflow 337612 bound.

Curves are integrated from curvature profiles with a fine midpoint rule (N steps per curve).
Part 1: plane paths with |kappa| <= 1 and length l in [0, 2*pi]; compare |gamma(l)-gamma(0)| with
        2 sin(l/2).
Part 2: Schur's theorem: a convex comparison arc sigma (kappa_sigma >= 0, total turning <= pi)
        against plane and space curves gamma with curvature <= kappa_sigma pointwise.
Part 3: the hook example: sigma turns monotonically by 3*pi/2 but does not lie on one side of its
        chord, and a curve gamma with the same turning budget ends closer to its start.
Writes results/b1/summary.txt and results/b1/b1_figure.pdf/.png. Seeded, so reruns give the same
numbers.
"""
import json
import os

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "b1")
os.makedirs(OUT, exist_ok=True)
rng = np.random.default_rng(20261129)
N = 2000  # integration steps per curve


def plane_curve(kappa, L):
    """Points of the unit-speed plane curve with curvature profile kappa (array of N) and length L."""
    ds = L / len(kappa)
    theta = np.concatenate([[0.0], np.cumsum(kappa * ds)])
    mid = 0.5 * (theta[:-1] + theta[1:])
    xy = np.concatenate([[[0.0, 0.0]], np.cumsum(np.stack([np.cos(mid), np.sin(mid)], 1) * ds, 0)])
    return xy


def space_curve(kappa, tau, L):
    """Unit-speed space curve from curvature and torsion profiles (Frenet frame, RK2 steps)."""
    ds = L / len(kappa)
    T = np.array([1.0, 0.0, 0.0]); Nv = np.array([0.0, 1.0, 0.0]); B = np.cross(T, Nv)
    p = np.zeros(3); pts = [p.copy()]
    for k, t in zip(kappa, tau):
        T2 = T + 0.5 * ds * k * Nv
        N2 = Nv + 0.5 * ds * (-k * T + t * B)
        B2 = B - 0.5 * ds * t * Nv
        p = p + ds * T2 / np.linalg.norm(T2)
        T = T + ds * k * N2; Nv = Nv + ds * (-k * T2 + t * B2); B = B - ds * t * N2
        T /= np.linalg.norm(T); Nv -= T * (Nv @ T); Nv /= np.linalg.norm(Nv); B = np.cross(T, Nv)
        pts.append(p.copy())
    return np.array(pts)


def random_profile(n, kind):
    """Random curvature profile in [-1, 1] on n steps."""
    if kind == "bangbang":
        cuts = np.sort(rng.integers(0, n, rng.integers(1, 6)))
        vals = rng.choice([-1.0, 0.0, 1.0], len(cuts) + 1)
        k = np.empty(n); start = 0
        for c, v in zip(list(cuts) + [n], vals):
            k[start:c] = v; start = c
        return k
    if kind == "smooth":
        s = np.linspace(0, 1, n)
        k = sum(rng.normal() * np.cos(2 * np.pi * j * s + rng.uniform(0, 2 * np.pi)) for j in range(6))
        return np.clip(k / max(1e-9, np.abs(k).max()) * rng.uniform(0.3, 1.0), -1, 1)
    if kind == "arc":  # curvature +-1 almost everywhere: near-extremal
        return np.full(n, rng.choice([-1.0, 1.0])) * (1 - rng.uniform(0, 0.05, n))
    raise ValueError(kind)


summary = {}

# ---- Part 1: MO 337612 bound -------------------------------------------------------------
M1 = 20000
ls, ds_, ratios, kinds = [], [], [], []
for i in range(M1):
    kind = ["bangbang", "smooth", "arc"][i % 3]
    l = rng.uniform(0.05, 2 * np.pi)
    xy = plane_curve(random_profile(N, kind), l)
    d = np.linalg.norm(xy[-1] - xy[0])
    b = 2 * np.sin(l / 2)
    ls.append(l); ds_.append(d); kinds.append(kind)
    ratios.append(d - b)
ls, ds_, ratios = map(np.array, (ls, ds_, ratios))
circle_err = max(abs(np.linalg.norm(plane_curve(np.ones(N), l)[-1]) - 2 * np.sin(l / 2))
                 for l in np.linspace(0.1, 2 * np.pi, 50))
summary["part1"] = {
    "paths": int(M1), "length_range": [0.05, float(2 * np.pi)], "steps_per_curve": N,
    "min_margin_d_minus_bound": float(ratios.min()),
    "paths_below_bound_by_more_than_1e-6": int((ratios < -1e-6).sum()),
    "unit_circle_arc_max_abs_error": float(circle_err),
}

# ---- Part 2: general Schur, plane and space curves ---------------------------------------
M2 = 3000
gap_plane, gap_space = [], []
for i in range(M2):
    L = rng.uniform(0.5, 6.0)
    raw = np.abs(random_profile(N, "smooth")) + 0.05
    k_sigma = raw / (raw.sum() * L / N) * rng.uniform(0.3, np.pi)  # total turning in [0.3, pi]
    sig = plane_curve(k_sigma, L)
    c_sigma = np.linalg.norm(sig[-1] - sig[0])
    frac = rng.uniform(0, 1, N)  # gamma's curvature is a random fraction of sigma's
    sign = np.where(rng.uniform(0, 1, N) < 0.8, 1.0, -1.0)
    gam = plane_curve(k_sigma * frac * sign, L)
    gap_plane.append(np.linalg.norm(gam[-1] - gam[0]) - c_sigma)
    if i < 600:
        tau = rng.normal(0, 2, N)
        g3 = space_curve(k_sigma * frac, tau, L)
        gap_space.append(np.linalg.norm(g3[-1] - g3[0]) - c_sigma)
gap_plane, gap_space = np.array(gap_plane), np.array(gap_space)
summary["part2"] = {
    "plane_pairs": int(M2), "space_pairs": int(len(gap_space)),
    "min_gap_plane": float(gap_plane.min()), "min_gap_space": float(gap_space.min()),
    "pairs_violating_by_more_than_1e-4": int((gap_plane < -1e-4).sum() + (gap_space < -1e-4).sum()),
}

# ---- Part 3: the hook (sigma not on one side of its chord) -------------------------------
r, a = 1.0, 10.0
n1, n2 = 5000, 3000
L_hook = a + 1.5 * np.pi * r
k_hook = np.concatenate([np.zeros(n1), np.full(n2, 1 / r)])
# both pieces with the same step: lengths a and 1.5*pi*r
ds_hook = np.concatenate([np.full(n1, a / n1), np.full(n2, 1.5 * np.pi * r / n2)])
def curve_var(kappa, dsv):
    theta = np.concatenate([[0.0], np.cumsum(kappa * dsv)])
    mid = 0.5 * (theta[:-1] + theta[1:])
    return np.concatenate([[[0.0, 0.0]], np.cumsum(np.stack([np.cos(mid), np.sin(mid)], 1) * dsv[:, None], 0)])
sig_h = curve_var(k_hook, ds_hook)
# gamma: straight, then a semicircle of radius r (turning pi), then straight (no further turning)
n2a = 2000
k_g = np.concatenate([np.zeros(n1), np.full(n2a, 1 / r), np.zeros(n2 - n2a)])
gam_h = curve_var(k_g, ds_hook)
c_s = np.linalg.norm(sig_h[-1] - sig_h[0]); c_g = np.linalg.norm(gam_h[-1] - gam_h[0])
summary["part3_hook"] = {
    "sigma": "straight 10 then circular arc of radius 1 turning 3*pi/2 (monotone, turning <= 2*pi, not right of chord)",
    "gamma": "straight 10, semicircle of radius 1, straight pi/2 (turns at most as sigma on every subarc)",
    "chord_sigma": float(c_s), "chord_gamma": float(c_g),
    "schur_conclusion_holds": bool(c_g >= c_s),
}

with open(os.path.join(OUT, "summary.json"), "w") as f:
    json.dump(summary, f, indent=2)

# ---- Figure ------------------------------------------------------------------------------
plt.rcParams.update({"font.size": 9, "font.family": "serif"})
fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.3))
order = rng.permutation(len(ls))[:6000]
colors = {"bangbang": "#4C72B0", "smooth": "#55A868", "arc": "#C44E52"}
names = {"bangbang": "piecewise $\\kappa\\in\\{-1,0,1\\}$", "smooth": "smooth $\\kappa$", "arc": "$|\\kappa|\\approx 1$"}
for k in ["bangbang", "smooth", "arc"]:
    idx = [i for i in order if kinds[i] == k]
    ax[0].scatter(ls[idx], ds_[idx], s=1.5, alpha=0.35, color=colors[k], label=names[k], rasterized=True)
lg = np.linspace(0, 2 * np.pi, 400)
ax[0].plot(lg, 2 * np.sin(lg / 2), color="black", lw=1.4, label=r"$2\sin(l/2)$")
ax[0].set_xlabel(r"length $l$"); ax[0].set_ylabel(r"$\|\gamma(l)-\gamma(0)\|$")
ax[0].set_title("(a) paths with $|\\kappa|\\leq 1$")
ax[0].set_xlim(0, 2 * np.pi); ax[0].set_ylim(0, 2 * np.pi)
ax[0].legend(loc="upper left", fontsize=7, markerscale=4, frameon=False)

# (b) example paths of length 4 around the unit-circle arc
l_ex = 4.0
for j in range(40):
    xy = plane_curve(random_profile(N, ["bangbang", "smooth"][j % 2]), l_ex)
    ax[1].plot(xy[:, 0], xy[:, 1], color="0.65", lw=0.5)
    ax[1].plot(xy[-1, 0], xy[-1, 1], "o", color="0.3", ms=2)
arc = plane_curve(np.ones(N), l_ex)
ax[1].plot(arc[:, 0], arc[:, 1], color="#C44E52", lw=1.6, label="unit-circle arc")
th = np.linspace(0, 2 * np.pi, 300)
ax[1].plot(2 * np.sin(l_ex / 2) * np.cos(th), 2 * np.sin(l_ex / 2) * np.sin(th), "k--", lw=0.9,
           label=r"radius $2\sin(l/2)$")
ax[1].plot(0, 0, "ko", ms=3)
ax[1].plot(arc[-1, 0], arc[-1, 1], "o", color="#C44E52", ms=3)
ax[1].set_aspect("equal"); ax[1].set_title(r"(b) endpoints of paths with $l=4$")
y0, y1 = ax[1].get_ylim(); ax[1].set_ylim(y0, y1 + 1.4)
ax[1].legend(loc="upper left", fontsize=7, frameon=False)

# (c) the hook
ax[2].plot(sig_h[:, 0], sig_h[:, 1], color="#4C72B0", lw=1.4, label=r"$\sigma$ (hook)")
ax[2].plot(gam_h[:, 0], gam_h[:, 1], color="#C44E52", lw=1.2, label=r"$\gamma$")
for c, col in [(sig_h, "#4C72B0"), (gam_h, "#C44E52")]:
    ax[2].plot([c[0, 0], c[-1, 0]], [c[0, 1], c[-1, 1]], color=col, lw=0.8, ls=":")
ax[2].set_aspect("equal"); ax[2].set_xlim(-0.5, 11.5); ax[2].set_ylim(-1.5, 3.5)
ax[2].set_title("(c) hook $\\sigma$ without right_of_chord:\nthe comparison fails")
ax[2].legend(loc="upper left", fontsize=7, frameon=False)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "b1_figure.pdf")); fig.savefig(os.path.join(OUT, "b1_figure.png"), dpi=200)
print(json.dumps(summary, indent=2))
