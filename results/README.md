# Results

Scripts and logs behind the evaluation of the paper "Schur's Comparison Theorem for Curves in Lean 4". The Lean files they measure are in `../Formal`.

| Path | Contents |
|---|---|
| `build_time.log` | Build timings on an Apple M3 (8 cores, 24 GB) for the working tree before the v1.1 tag |
| `axioms.txt` | `#print axioms` output for the 12 main theorems |
| `compile_variants/` | Two variants of one step of `lower_bound`: `ApplyTest.lean` compiles, `InnerSLTest.lean` does not; outputs and exit codes |
| `formalization_search.md` | The search for earlier formalizations of Schur's theorem (29 November 2026): queries, sources and findings |
| `a1/` | Check of the counterexample file `SchurSharp.lean` |
| `a2/` | Proof-engineering metrics: sizes, de Bruijn factors, dependency counts (`deps.txt`) and `lake env lean --profile` output per file |
| `b1/` | Numerical illustration (Figure 1) |
| `b2/` | Kinematic check on NGSIM Peachtree Street (Figure 2); `R5/` and `R6/` are the runs with R = 5 m and 6 m; `v1_vehicle_id_only/` is the first run, which keyed tracks by vehicle ID only and was corrected |
| `b2_ngsim/raw_sha256.txt` | SHA-256 of the five NGSIM files used |
| `b2_lrv/` | Kinematic check on the Apollo 17 LRV route (Figure 3); `raw_sha256.txt` lists the route files used |
| `scripts/` | The scripts that produce the folders above |

Raw data are not included. The NGSIM Peachtree Street data are at doi:10.21949/1504477 (CC BY-SA 3.0), and the Apollo 17 route files are in the Apollo 17 landing-site GIS products of Haase et al. (2019) at USGS Astropedia. `b2_ngsim.py` and `b2_lrv.py` take the folder that holds these files as their argument. The per-window CSV files are not included; the scripts write them.

`a2_metrics.py` also needs the arXiv texts of Kusner and Sullivan (dg-ga/9702001v1) and Sullivan (math/0606007v2) as plain text; it extracts Lemma 5.1 and Theorem 5.1 from them. Those extracts are not included.
