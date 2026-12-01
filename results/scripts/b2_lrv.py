"""B2 (space case): certified turn radii along the Apollo 17 Lunar Roving Vehicle traverse.

Data: Haase et al. (2019), Apollo 17 landing-site GIS (USGS Astropedia, Apollo17_PDS_fullPackage_Haase.zip):
APOLLO17_TRAVERSE_2018 (9 polylines, UTM_MOON, metres) and APOLLO17_CONTROLPOINTS_2018 (stations, LM).
The route was reconstructed from the NASA traverse map and LROC NAC images; it is not a measured track.

Certificate. Let p_0, ..., p_n be route vertices that the LRV passed in order, c_k = |p_{k+1} - p_k|,
L_poly = sum c_k and d = |p_n - p_0|. Fix R. If the path has curvature at most 1/R and the path between
consecutive vertices is no longer than pi R, the endpoint bound (MathOverflow 337612, scaled by R) gives
a_k <= 2R arcsin(c_k / 2R), so the window's length L satisfies L_poly <= L <= L_up(R) = sum 2R arcsin(c_k / 2R).
If L_up(R) <= pi R, then d >= 2R sin(L_poly / 2R). So when d < 2R sin(L_poly / 2R) and L_up(R) <= pi R,
the path turns at radius below R somewhere in the window. The smallest such R over the window, R_cert,
bounds the tightest turn radius in that stretch from above. The LRV's minimum turning radius is 3.1 m
(NASA LRV Operations Handbook), so a window with R_cert < 3.1 m asks for a turn the LRV could not make.

Writes results/b2_lrv/summary.json and results/b2_lrv/b2_lrv_figure.pdf/.png.
"""
import json
import os
import struct
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.colors import LogNorm

G = sys.argv[1]
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "b2_lrv")
os.makedirs(OUT, exist_ok=True)
R_LRV = 3.1
MAXSTEPS = 12


def read_shp(path):
    b = open(path, "rb").read()
    p, recs = 100, []
    while p < len(b):
        num, clen = struct.unpack(">ii", b[p:p + 8]); p += 8
        rb = b[p:p + 2 * clen]; p += 2 * clen
        st = struct.unpack("<i", rb[:4])[0]
        if st in (3, 13, 23):
            nparts, npts = struct.unpack("<ii", rb[36:44])
            off = 44 + 4 * nparts
            recs.append(np.frombuffer(rb[off:off + 16 * npts], dtype="<f8").reshape(npts, 2).copy())
        elif st in (1, 11, 21):
            recs.append(np.frombuffer(rb[4:20], dtype="<f8").copy())
    return recs


def read_dbf_names(path):
    b = open(path, "rb").read()
    nrec, hlen, rlen = struct.unpack("<IHH", b[4:12])
    return [b[hlen + i * rlen + 1 + 3: hlen + (i + 1) * rlen].decode("latin1").strip() for i in range(nrec)]


routes = read_shp(os.path.join(G, "APOLLO17_TRAVERSE_2018.SHP"))
cps_lonlat = read_shp(os.path.join(G, "APOLLO17_CONTROLPOINTS_2018.SHP"))


def utm_moon(lon, lat):
    """Spherical transverse Mercator of APOLLO17_TRAVERSE_2018.PRJ: R = 1737400 m, central meridian
    30.7 E, scale 1, false easting 500000 m (the control points are in geographic degrees)."""
    Rm, lam0 = 1737400.0, np.radians(30.7)
    phi, lam = np.radians(lat), np.radians(lon) - lam0
    B = np.cos(phi) * np.sin(lam)
    x = 0.5 * Rm * np.log((1 + B) / (1 - B)) + 500000.0
    y = Rm * np.arctan2(np.tan(phi), np.cos(lam))
    return np.array([x, y])


cps = [utm_moon(p[0], p[1]) for p in cps_lonlat]
names = read_dbf_names(os.path.join(G, "APOLLO17_CONTROLPOINTS_2018.DBF"))


def bisect(f, lo, hi, it=80):
    """Vectorized bisection for the boundary of a predicate that is False at lo and True at hi."""
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        ok = f(mid)
        hi = np.where(ok, mid, hi); lo = np.where(ok, lo, mid)
    return hi


windows = []  # (route, i, j, L_poly, d, R_cert)
ra_all = []   # per-window floor: smallest R at which the per-step bound applies (R >= c_max/2, L_up(R) <= pi R)
seg_cert = []
for r, P in enumerate(routes):
    keep = np.r_[True, np.linalg.norm(np.diff(P, axis=0), axis=1) > 1e-6]
    P = P[keep]
    c = np.linalg.norm(np.diff(P, axis=0), axis=1)
    n = len(P)
    best = np.full(n - 1, np.inf)
    I, J = [], []
    for i in range(n - 1):
        for j in range(i + 2, min(n, i + 1 + MAXSTEPS)):
            I.append(i); J.append(j)
    I, J = np.array(I), np.array(J)
    if len(I) == 0:
        seg_cert.append(best); continue
    Cc = np.r_[0, np.cumsum(c)]
    L = Cc[J] - Cc[I]
    d = np.linalg.norm(P[J] - P[I], axis=1)
    # padded step lengths for L_up
    S = np.zeros((len(I), MAXSTEPS))
    for k in range(MAXSTEPS):
        idx = I + k
        S[:, k] = np.where(idx < J, c[np.minimum(idx, n - 2)], 0.0)
    cmax = S.max(axis=1)
    # R_b: largest R >= L/pi with 2R sin(L/2R) <= d (violation for every larger R)
    g = lambda Rv: 2 * Rv * np.sin(L / (2 * Rv)) > d
    lo = L / np.pi; hi = np.full_like(L, 1e7)
    straight = d >= L * (1 - 1e-12)
    Rb = np.where(g(lo), lo, bisect(g, lo, hi))
    # R_a: smallest R >= cmax/2 with L_up(R) <= pi R
    def lup_ok(Rv):
        x = np.minimum(S / (2 * Rv[:, None]), 1.0)
        return (2 * Rv[:, None] * np.arcsin(x)).sum(axis=1) <= np.pi * Rv
    lo2 = np.maximum(cmax / 2, 1e-6); hi2 = np.maximum(lo2 * 1e4, 1e5)
    Ra = np.where(lup_ok(lo2), lo2, bisect(lup_ok, lo2, hi2))
    Rc = np.maximum(Ra, Rb)
    ra_all.extend(Ra.tolist())
    Rc[straight] = np.inf
    for a, b_, l_, d_, rc in zip(I, J, L, d, Rc):
        windows.append((r, int(a), int(b_), float(l_), float(d_), float(rc)))
        if np.isfinite(rc):
            best[a:b_] = np.minimum(best[a:b_], rc)
    seg_cert.append(best)
    routes[r] = P

Rc_all = np.array([w[5] for w in windows])
fin = np.isfinite(Rc_all)
summary = {
    "routes": len(routes), "vertices": int(sum(len(P) for P in routes)),
    "route_length_m": round(float(sum(np.linalg.norm(np.diff(P, axis=0), axis=1).sum() for P in routes)), 1),
    "vertex_spacing_median_m": round(float(np.median(np.concatenate([np.linalg.norm(np.diff(P, axis=0), axis=1) for P in routes]))), 2),
    "windows": len(windows), "windows_with_finite_certificate": int(fin.sum()),
    "R_LRV_m": R_LRV,
    "windows_requiring_turn_below_R_LRV": int((Rc_all < R_LRV).sum()),
    "windows_testable_at_R_LRV": int((np.array(ra_all) <= R_LRV).sum()),
    "testable_note": "a window can be flagged at R only if R is at least its floor max(c_max/2, smallest R with L_up(R) <= pi R)",
    "smallest_certified_radius_m": round(float(Rc_all[fin].min()), 3),
    "certified_radius_quantiles_m": {q: round(float(np.quantile(Rc_all[fin], q)), 2) for q in (0.01, 0.1, 0.5)},
    "assumption": "the LRV passed the route vertices in order, and its path between consecutive vertices is no longer than pi R",
}
kmin = int(np.argmin(np.where(fin, Rc_all, np.inf)))
summary["tightest_window"] = {"route": windows[kmin][0] + 1, "i": windows[kmin][1], "j": windows[kmin][2],
                              "L_poly_m": round(windows[kmin][3], 2), "chord_m": round(windows[kmin][4], 2),
                              "R_cert_m": round(windows[kmin][5], 3)}
with open(os.path.join(OUT, "summary.json"), "w") as f:
    json.dump(summary, f, indent=2)
print(json.dumps(summary, indent=2))

# ---- Figure -------------------------------------------------------------------------------
plt.rcParams.update({"font.size": 9, "font.family": "serif"})
fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.7), gridspec_kw={"width_ratios": [1.35, 0.9, 0.95]})
lm = None
for nm, p in zip(names, cps):
    if nm == "LM":
        lm = p
o = lm if lm is not None else routes[0][0]
norm = LogNorm(vmin=max(1.0, np.nanmin(Rc_all[fin])), vmax=300)
for P, best in zip(routes, seg_cert):
    Q = (P - o) / 1000.0
    segs = np.stack([Q[:-1], Q[1:]], axis=1)
    val = np.where(np.isfinite(best), best, 300)
    lc = LineCollection(segs, cmap="viridis_r", norm=norm, linewidths=1.6)
    lc.set_array(val); ax[0].add_collection(lc)
for nm, p in zip(names, cps):
    if "LRV/ center" in nm or nm == "LM":
        q = (p - o) / 1000.0
        ax[0].plot(q[0], q[1], "k^" if nm == "LM" else "ko", ms=4 if nm == "LM" else 2.5)
        lab = "LM" if nm == "LM" else nm.split(",")[0].replace("Station ", "S")
        off = {"LM": (-14, -10), "S6": (4, 5), "S7": (4, -10), "S2": (-14, -2), "S9": (-15, 3)}.get(lab, (3, 3))
        ax[0].annotate(lab, (q[0], q[1]), textcoords="offset points", xytext=off, fontsize=7)
ax[0].autoscale(); ax[0].set_aspect("equal")
ax[0].set_xlabel("east of LM (km)"); ax[0].set_ylabel("north of LM (km)")
ax[0].set_title("(a) Apollo 17 LRV traverse, 1972")
cb = fig.colorbar(lc, ax=ax[0], fraction=0.035, pad=0.02); cb.set_label("smallest flagging radius (m)")
# (b) distribution of certified radii
ax[1].hist(Rc_all[fin], bins=np.logspace(0, 4, 40), color="#4C72B0")
ax[1].axvline(R_LRV, color="#C44E52", lw=1.2, label="LRV minimum, 3.1 m")
ax[1].set_xscale("log"); ax[1].set_xlabel("smallest flagging radius $R_{flag}$ (m)"); ax[1].set_ylabel("windows")
ax[1].set_title("(b) windows of up to 12 route steps"); ax[1].set_ylim(0, ax[1].get_ylim()[1] * 1.2); ax[1].legend(loc="upper left", fontsize=7, frameon=False)
# (c) the tightest certified window
r, i, j, L, d, rc = windows[kmin]
P = routes[r]
a, b_ = max(0, i - 4), min(len(P), j + 5)
Q = P[a:b_] - P[i]
ax[2].plot(Q[:, 0], Q[:, 1], ".-", color="0.6", ms=3, lw=0.8)
W = P[i:j + 1] - P[i]
ax[2].plot(W[:, 0], W[:, 1], ".-", color="#C44E52", ms=4, lw=1.2)
ax[2].plot([0, W[-1, 0]], [0, W[-1, 1]], "k:", lw=0.9)
th = np.linspace(0, 2 * np.pi, 200)
ax[2].set_aspect("equal", adjustable="datalim")
ax[2].set_xlabel("m"); ax[2].set_ylabel("m")
ax[2].set_title("(c) the tightest stretch")
ax[2].text(0.03, 0.04, f"L = {L:.1f} m, chord = {d:.1f} m\n$R_{{flag}}$ = {rc:.1f} m > 3.1 m", transform=ax[2].transAxes, fontsize=7)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "b2_lrv_figure.pdf")); fig.savefig(os.path.join(OUT, "b2_lrv_figure.png"), dpi=200)
