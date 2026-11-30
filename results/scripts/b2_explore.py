import csv, glob, os, sys, collections
import numpy as np
D = sys.argv[1]
rows = []
for f in sorted(glob.glob(os.path.join(D, "peachtree_*.csv"))):
    with open(f) as fh:
        rows += list(csv.DictReader(fh))
print("rows", len(rows))
cnt = collections.Counter((r["v_class"]) for r in rows); print("v_class rows", cnt)
veh = {}
for r in rows:
    veh.setdefault(r["vehicle_id"], []).append(r)
print("vehicle ids", len(veh))
mv = collections.Counter(); per_int = collections.Counter(); dirc = collections.Counter()
times = []
for vid, rs in veh.items():
    mv[tuple(sorted(set(r["movement"] for r in rs)))] += 1
    for r in rs:
        if r["movement"] in ("2", "3"): per_int[(r["int_id"], r["movement"])] += 1
    times.append(int(rs[0]["global_time"]))
print("movement sets per vehicle (top)", mv.most_common(8))
print("turn rows by (int_id, movement)", sorted(per_int.items())[:20])
x = np.array([float(r["local_x"]) for r in rows]); y = np.array([float(r["local_y"]) for r in rows])
print("local_x ft range", x.min(), x.max(), "local_y ft range", y.min(), y.max())
gt = np.array([int(r["global_time"]) for r in rows]); print("global_time ms range", gt.min(), gt.max(), "periods split at gaps:", np.sort(np.unique(gt//(15*60*1000)))[:10])
# dup vehicle ids across periods?
multi = sum(1 for rs in veh.values() if (max(int(r["global_time"]) for r in rs) - min(int(r["global_time"]) for r in rs)) > 30*60*1000)
print("vehicle ids spanning > 30 min (reused ids):", multi)
fr = collections.Counter(len(rs) for rs in veh.values()); print("median rows per id", np.median([len(rs) for rs in veh.values()]))
