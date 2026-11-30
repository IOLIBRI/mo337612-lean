"""B2: the endpoint bound as a kinematic check on NGSIM Peachtree Street trajectories.

Test. Suppose the recorded points p_0, ..., p_n (10 Hz) lie, in order, on a C^1 path of curvature
at most 1/R. Each step's arc a_k satisfies c_k >= 2R sin(a_k / 2R) (the MathOverflow 337612 bound,
scaled by R), so a_k <= 2R arcsin(c_k / 2R) when a_k <= pi R, which holds for any speed below
pi R / 0.1 s. With L_poly = sum c_k and L_up = sum 2R arcsin(c_k / 2R), the path length L of the
window satisfies L_poly <= L <= L_up. If L_up <= pi R, the bound 2R sin(L / 2R) increases in L, so
the chord d = |p_n - p_0| must satisfy d >= 2R sin(L_poly / 2R). A window that violates this cannot
come from any forward-moving vehicle whose path curvature is at most 1/R, so a flagged window shows a
recording error or a reversal.

Data: U.S. DOT FHWA, NGSIM Vehicle Trajectories and Supporting Data, Peachtree Street, Atlanta
(doi:10.21949/1504477), CC BY-SA 3.0. Coordinates in feet, converted to metres. The files hold two recording periods that reuse vehicle IDs,
so a track is keyed by (vehicle_id, period), period = (global_time - 100 frame_id) // 1000.
Writes results/b2/summary.json, results/b2/flagged_windows.csv and results/b2/b2_figure.pdf/.png.
"""
import csv
import glob
import json
import os
import sys

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

RAW = sys.argv[1]
R = float(os.environ.get("B2_R", "4.0"))  # metres; 4 m is the reported run, other values are the sensitivity runs
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "b2" if R == 4.0 else f"b2/R{R:g}")
os.makedirs(OUT, exist_ok=True)
FT = 0.3048
LMIN = 2.0                  # metres, shortest window checked
MAXSTEPS = 150              # at most 15 s per window
TOLS = [0.0, 0.25, 0.5]     # metres of slack on the chord

rows = []
for f in sorted(glob.glob(os.path.join(RAW, "peachtree_*.csv"))):
    with open(f) as fh:
        rows += list(csv.DictReader(fh))

by_vid = {}
for r in rows:
    if r["v_class"] != "2":
        continue
    period = (int(r["global_time"]) - 100 * int(r["frame_id"])) // 1000
    by_vid.setdefault((r["vehicle_id"], period), []).append(r)

trajs = []  # (vid, frames, xy[m], speed[m/s], movement codes)
for vid, rs in by_vid.items():
    rs.sort(key=lambda r: int(r["frame_id"]))
    fr = np.array([int(r["frame_id"]) for r in rs])
    xy = np.array([[float(r["local_x"]), float(r["local_y"])] for r in rs]) * FT
    v = np.array([float(r["v_vel"]) for r in rs]) * FT
    mv = np.array([int(r["movement"]) for r in rs])
    cut = np.where(np.diff(fr) != 1)[0] + 1
    for a, b in zip(np.r_[0, cut], np.r_[cut, len(fr)]):
        if b - a >= 3:
            trajs.append((vid, fr[a:b], xy[a:b], v[a:b], mv[a:b]))

f_bound = lambda L: 2 * R * np.sin(L / (2 * R))
n_windows = 0
worst = []          # per window start: (margin, L_poly, d, vid, i, j, mean speed, turning)
all_L, all_d, all_mov = [], [], []
rng = np.random.default_rng(7)
for vid, fr, xy, v, mv in trajs:
    c = np.linalg.norm(np.diff(xy, axis=0), axis=1)
    up = 2 * R * np.arcsin(np.minimum(c / (2 * R), 1.0))
    C = np.r_[0, np.cumsum(c)]
    U = np.r_[0, np.cumsum(up)]
    n = len(xy)
    for i in range(n - 1):
        jmax = min(n - 1, i + MAXSTEPS, int(np.searchsorted(U, U[i] + np.pi * R, side="right")) - 1)
        if jmax <= i:
            continue
        js = np.arange(i + 1, jmax + 1)
        L = C[js] - C[i]
        ok = L >= LMIN
        if not ok.any():
            continue
        js, L = js[ok], L[ok]
        d = np.linalg.norm(xy[js] - xy[i], axis=1)
        m = d - f_bound(L)
        n_windows += len(js)
        k = int(np.argmin(m))
        sp = L[k] / (0.1 * (js[k] - i))
        turning = bool((mv[i:js[k] + 1] != 1).any())
        worst.append((float(m[k]), float(L[k]), float(d[k]), vid, int(fr[i]), int(fr[js[k]]), float(sp), turning))
        if rng.uniform() < 0.02:  # sample of windows for the scatter plot
            t = rng.integers(0, len(js))
            all_L.append(float(L[t])); all_d.append(float(d[t])); all_mov.append(float(L[t] / (0.1 * (js[t] - i))))

W = np.array([w[0] for w in worst])
moving = np.array([w[6] >= 2.0 for w in worst])
turning = np.array([w[7] for w in worst])
summary = {
    "R_m": R, "L_min_m": LMIN, "max_window_s": MAXSTEPS / 10,
    "vehicles_auto": len(by_vid), "vehicle_ids_auto": len({k[0] for k in by_vid}),
    "recording_periods": sorted({k[1] for k in by_vid}), "trajectory_pieces": len(trajs),
    "windows_checked": int(n_windows), "window_starts": int(len(worst)),
    "by_tolerance": {},
}
for tol in TOLS:
    bad = W < -tol
    vids = {w[3] for w, b in zip(worst, bad) if b}
    summary["by_tolerance"][f"{tol}"] = {
        "window_starts_flagged": int(bad.sum()),
        "share_of_window_starts": round(float(bad.mean()), 5),
        "flagged_while_moving_(mean_speed>=2m/s)": int((bad & moving).sum()),
        "flagged_in_turning_movements": int((bad & turning).sum()),
        "vehicles_with_a_flag": len(vids),
        "share_of_vehicles": round(len(vids) / len(by_vid), 4),
    }
summary["largest_violation_m"] = round(float(-W.min()), 3)
for tol in TOLS:
    bad = (W < -tol) & moving
    summary["by_tolerance"][f"{tol}"]["vehicles_with_a_flag_while_moving"] = len({w[3] for w, b in zip(worst, bad) if b})
summary["note"] = ("A window start is flagged when the worst window from it violates the bound by more than the tolerance; "
                   "'moving' means the mean speed L_poly / duration of that window is at least 2 m/s. The test assumes forward motion: "
                   "a vehicle that reverses would also be flagged.")
with open(os.path.join(OUT, "summary.json"), "w") as f:
    json.dump(summary, f, indent=2)
order = np.argsort(W)
with open(os.path.join(OUT, "flagged_windows.csv"), "w", newline="") as f:
    wr = csv.writer(f)
    wr.writerow(["margin_m", "L_poly_m", "chord_m", "vehicle_id", "period", "frame_start", "frame_end", "mean_speed_mps", "turning"])
    for k in order:
        if W[k] < 0:
            wr.writerow([round(worst[k][0], 4), round(worst[k][1], 3), round(worst[k][2], 3), worst[k][3][0], worst[k][3][1]] + list(worst[k][4:]))
print(json.dumps(summary, indent=2))

# ---- Figure -------------------------------------------------------------------------------
plt.rcParams.update({"font.size": 9, "font.family": "serif"})
seg = {}
for vid, fr, xy, v, mv in trajs:
    seg.setdefault(vid, []).append((fr, xy))
def piece(vid, f0, f1, pad):
    for fr, xy in seg[vid]:
        if (fr == f0).any() and (fr == f1).any():
            sel = (fr >= f0 - pad) & (fr <= f1 + pad)
            return fr[sel], xy[sel], (fr[sel] >= f0) & (fr[sel] <= f1)
    raise KeyError(vid)
def window_of(vid):
    k = [o for o in order if worst[o][3][0] == vid][0]
    return worst[k]
fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.5), gridspec_kw={"width_ratios": [1.0, 1.15, 1.05]})
# (a) a left turn recorded as a hairpin
m, L, d, vid, f0, f1, sp, tu = window_of("83")
fr, xy, w = piece(vid, f0, f1, 40)
ax[0].plot(xy[:, 1], xy[:, 0], "-", color="0.65", lw=1.0)
ax[0].plot(xy[w, 1], xy[w, 0], ".-", color="#C44E52", ms=3, lw=1.0)
p0, p1 = xy[fr == f0][0], xy[fr == f1][0]
ax[0].plot([p0[1], p1[1]], [p0[0], p1[0]], "k:", lw=1.0)
ax[0].annotate("start", (p0[1], p0[0]), textcoords="offset points", xytext=(4, -10), fontsize=7)
ax[0].set_aspect("equal", adjustable="datalim")
ax[0].set_xlabel("along Peachtree St (m)"); ax[0].set_ylabel("across (m)")
ax[0].set_title(f"(a) vehicle {vid[0]}, left turn")
ax[0].text(0.03, 0.04, f"L = {L:.1f} m, chord = {d:.2f} m\nbound $2R\\sin(L/2R)$ = {f_bound(L):.1f} m",
           transform=ax[0].transAxes, fontsize=7)
# (b) density of moving windows against the bound
Lm = np.array(all_L); Dm = np.array(all_d); mv_ = np.array(all_mov) >= 2.0
hb = ax[1].hexbin(Lm[mv_], Dm[mv_], gridsize=45, bins="log", cmap="Blues", mincnt=1,
                  extent=(0, np.pi * R, 0, np.pi * R), linewidths=0)
Ls = np.linspace(0, np.pi * R, 300)
ax[1].fill_between(Ls, 0, f_bound(Ls), color="#C44E52", alpha=0.10, lw=0)
ax[1].plot(Ls, f_bound(Ls), "k", lw=1.3, label=r"$2R\sin(L/2R)$, $R=4$ m")
FLm = np.array([[w[1], w[2]] for w in worst if w[0] < -0.5 and w[6] >= 2.0])
sub = FLm[np.random.default_rng(1).permutation(len(FLm))[:300]]
ax[1].scatter(sub[:, 0], sub[:, 1], s=3, color="#C44E52", label="flagged, moving (> 0.5 m)", zorder=3)
ax[1].set_xlim(0, np.pi * R); ax[1].set_ylim(0, np.pi * R)
ax[1].set_xlabel(r"path length $L$ of the window (m)"); ax[1].set_ylabel("chord (m)")
ax[1].set_title("(b) moving windows (density)")
ax[1].legend(fontsize=7, frameon=False, loc="upper left")
# (c) a forward-and-back jump in time
m, L, d, vid, f0, f1, sp, tu = window_of("1037")
fr, xy, w = piece(vid, f0, f1, 60)
t = (fr - fr[0]) / 10.0
ax[2].plot(t, xy[:, 1], "-", color="0.55", lw=1.0)
ax[2].plot(t[w], xy[w, 1], ".-", color="#C44E52", ms=3, lw=1.0)
ax[2].set_xlabel("time (s)"); ax[2].set_ylabel("along Peachtree St (m)")
ax[2].set_title(f"(c) vehicle {vid[0]}: a jump and back")
ax[2].text(0.03, 0.04, f"L = {L:.1f} m, chord = {d:.2f} m", transform=ax[2].transAxes, fontsize=7)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "b2_figure.pdf")); fig.savefig(os.path.join(OUT, "b2_figure.png"), dpi=200)
