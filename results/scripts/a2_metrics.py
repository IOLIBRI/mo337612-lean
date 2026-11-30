"""A2: proof-engineering metrics.

Sizes of the Lean sources (lines, characters, gzip bytes; with and without comments), the de Bruijn
factor (gzip size of the formal text / gzip size of the informal text) for two informal proofs,
and the per-file cumulative profile from `lake env lean --profile` (import time excluded).

Informal texts: Kusner-Sullivan, Lemma 5.1 (statement and proof), and Sullivan, Theorem 5.1
(statement and proof), extracted from the arXiv text of dg-ga/9702001 and math/0606007 into
results/a2/informal_*.txt. They are used only for measurement.
"""
import gzip
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "..")
A2 = os.path.join(RES, "a2")
LEAN = sys.argv[1]  # path to mo337612-lean
SCRATCH = sys.argv[2]  # folder with ks97.txt and sullivan.txt


def gz(s):
    return len(gzip.compress(s.encode("utf-8"), 9))


def strip_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)  # block comments and docstrings
    src = re.sub(r"--[^\n]*", "", src)
    return "\n".join(l for l in src.split("\n") if l.strip())


def lines(path, a, b):
    with open(path, encoding="utf-8") as f:
        L = f.read().split("\n")
    return "\n".join(L[a - 1:b])


def size(s):
    return {"lines": s.count("\n") + (0 if s.endswith("\n") else 1), "chars": len(s), "gzip_bytes": gz(s)}


# ---- informal texts ------------------------------------------------------------------------
ks = open(os.path.join(SCRATCH, "ks97.txt"), encoding="utf-8").read()
i0 = ks.index("Lemma 5.1. If")
i1 = ks.index("Definition. For any b")
informal_ks = ks[i0:i1].strip()
su = open(os.path.join(SCRATCH, "sullivan.txt"), encoding="utf-8").read()
j0 = su.index("Theorem 5.1 (Schur")
j1 = su.index("The special case of Schur")
informal_su = su[j0:j1].strip()
informal_su = re.sub(r"\n\s*Curves of Finite Total Curvature\s*\n\s*15\s*\n", "\n", informal_su)  # page header
for name, txt in [("informal_ks_lemma51.txt", informal_ks), ("informal_sullivan_thm51.txt", informal_su)]:
    with open(os.path.join(A2, name), "w", encoding="utf-8") as f:
        f.write(txt + "\n")
parallel_sentence = su[su.index("By convexity, we can find"):su.index("Note that the\nconvexity")].strip()

# ---- formal texts --------------------------------------------------------------------------
F = lambda n: os.path.join(LEAN, "Formal", n)
mo = open(F("Mo337612.lean"), encoding="utf-8").read()
schur = open(F("Schur.lean"), encoding="utf-8").read()
curv = open(F("SchurCurvature.lean"), encoding="utf-8").read()
smo = open(F("SchurMO.lean"), encoding="utf-8").read()
sharp = open(F("SchurSharp.lean"), encoding="utf-8").read()

# Mo337612: the definition of Admissible (lines 45-50) and lower_bound (lines 110-148)
mo_lower = lines(F("Mo337612.lean"), 45, 50) + "\n" + lines(F("Mo337612.lean"), 110, 148)
# Schur route: Schur.lean and SchurCurvature.lean after their module docstrings
schur_body = schur[schur.index("namespace OMA.Schur"):]
curv_body = curv[curv.index("namespace OMA.Schur"):]
schur_route = schur_body + "\n" + curv_body
exists_parallel = lines(F("Schur.lean"), 110, 242)

metrics = {"files": {}, "de_bruijn": {}, "profile_ms_excluding_import": {}}
for name, src in [("Mo337612.lean", mo), ("Schur.lean", schur), ("SchurCurvature.lean", curv),
                  ("SchurMO.lean", smo), ("SchurSharp.lean", sharp)]:
    decls = len(re.findall(r"^(theorem|lemma|def|noncomputable def|structure|abbrev) ", src, re.M))
    metrics["files"][name] = {**size(src), "code_only": size(strip_comments(src)), "declarations": decls}


def db(formal, informal):
    return {"formal": size(formal), "formal_code_only": size(strip_comments(formal)),
            "informal": size(informal),
            "de_bruijn_gzip": round(gz(formal) / gz(informal), 2),
            "de_bruijn_gzip_code_only": round(gz(strip_comments(formal)) / gz(informal), 2)}


metrics["de_bruijn"]["MO bound: Admissible + lower_bound vs Kusner-Sullivan Lemma 5.1"] = db(mo_lower, informal_ks)
metrics["de_bruijn"]["Schur: Schur.lean + SchurCurvature.lean vs Sullivan Theorem 5.1"] = db(schur_route, informal_su)
metrics["de_bruijn"]["parallel tangent: ConvexArc.exists_parallel vs one sentence of Sullivan"] = db(exists_parallel, parallel_sentence)

# ---- profiles ------------------------------------------------------------------------------
unit = {"ms": 1.0, "s": 1000.0, "us": 0.001, "μs": 0.001}
for name in ["Mo337612", "Schur", "SchurCurvature", "SchurMO", "SchurSharp"]:
    txt = open(os.path.join(A2, f"profile_{name}.txt"), encoding="utf-8").read()
    block = txt[txt.index("cumulative profiling times:"):]
    cats = {}
    for m in re.finditer(r"^\t(.+?) ([0-9.]+)(ms|s|us|μs)$", block, re.M):
        cats[m.group(1)] = float(m.group(2)) * unit[m.group(3)]
    work = {k: v for k, v in cats.items() if k not in ("import", "blocked (unaccounted)")}
    top = sorted(work.items(), key=lambda kv: -kv[1])[:5]
    metrics["profile_ms_excluding_import"][name] = {
        "total": round(sum(work.values())), "top5": {k: round(v) for k, v in top}}

with open(os.path.join(A2, "metrics.json"), "w", encoding="utf-8") as f:
    json.dump(metrics, f, indent=2, ensure_ascii=False)
print(json.dumps(metrics, indent=2, ensure_ascii=False))
