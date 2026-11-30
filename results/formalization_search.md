# exp-formalization-search: search for earlier formalizations

Date: 2026-11-29 (UTC). Question: is there an earlier machine-checked proof of Schur's comparison
theorem for curves (or of the MathOverflow 337612 bound) in Lean, Isabelle, HOL Light, Coq (Rocq)
or Mizar? Runner: Claude (Anthropic) in the author's session, with the author's GitHub CLI login.

## Queries and results

| # | Source | Query | Result |
|---|--------|-------|--------|
| 1 | Web search (extended) | formalization "Schur's comparison theorem" curves proof assistant | Mathematical papers only (arXiv:2607.15106, arXiv:2301.03732, Springer 10.1007/s00022-023-00700-7, arXiv:math/0606007); no formalization |
| 2 | Web search (extended) | Lean Mathlib curvature of curves formalization Frenet total curvature Fenchel theorem | No Lean formalization of curve curvature, Frenet frame or Fenchel's theorem |
| 3 | Web search | Isabelle Archive of Formal Proofs curvature curves differential geometry plane curves | No AFP entry on curvature of plane curves |
| 4 | Web search | HOL Light OR Coq OR Mizar formalization Fenchel Fary-Milnor total curvature curve theorem | Informal sources only |
| 5 | Web search | leanprover zulip Schur theorem curves curvature chord comparison formalize | Zulip thread "Differential geometry problems for undergrad final project?" (Nov 4-5, 2025); no Schur formalization started |
| 6 | Web search | Mizar "Formalized Mathematics" curvature of curves OR "Schur" arm lemma Cauchy formalization | Mizar article on arc length of curves (Formalized Mathematics 32(1), 2024, forma-2024-0016); no curvature or Schur |
| 7 | GitHub code search, leanprover-community/mathlib4 | curvature; Frenet; totalCurvature; "Schur comparison"; chord | No curve-curvature code (hits: VirtuallyCyclic, Doubling; chord hits are circle/graph lemmas) |
| 8 | GitHub PR search, mathlib4 | curvature curve; Frenet; signed curvature; total curvature; Schur | Open PRs #36731 (Frénet frame, plane curves) and #38348 (Frenet-Serret, curves in R^3); Schur hits are Schur's lemma / Schur triangulation |
| 9 | GitHub code search, language Lean | "Schur comparison"; "total curvature"; "signed curvature curve"; "Fenchel theorem curve"; "chord arc curvature" | No Schur comparison theorem; total-curvature hits in facebookresearch/atlas-lean (FaryMilnorWanted.lean, lattice Umlaufsatz) and unrelated projects |
| 10 | facebookresearch/atlas-lean full file tree (54,968 paths) | names matching schur, fary, fenchel, frenet, umlauf, curvature, curve | FaryMilnorWanted.lean (statement only, theorem_wanted), Euclidean/Ropelength.lean (thickness, no Schur), Euclidean/HypersurfaceCurvature.lean (mean curvature of level sets); no Schur comparison |
| 11 | leanprover/lean-eval | curvature | Problems fary_milnor and hopf_umlaufsatz (statements with sorry; status archived) |
| 12 | GitHub code search, isabelle-prover/mirror-afp-devel | curvature; Schur | Gromov_Hyperbolicity, Sigmoid_Universal_Approximation; Schur_Decomposition (matrices) |
| 13 | GitHub code search, jrh13/hol-light | curvature | No hits |
| 14 | GitHub code search, language Coq | "total curvature"; "curvature curve"; curvature; Schur | Unrelated (GIS clothoid curvature, graph curvature, Schur polynomials) |

## Finding

No formalization of Schur's comparison theorem for curves, and none of the MathOverflow 337612
bound, was found in any of the sources above.

## Coverage limits

GitHub code search uses the legacy engine, which indexes default branches and may skip files.
Private repositories and code hosted outside GitHub are not covered. Mizar was checked through
web search only. Results reflect index state on 2026-11-29.
