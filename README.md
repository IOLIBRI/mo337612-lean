# Sharp endpoint bound for plane paths of average curvature at most 1, in Lean 4

`Formal/Mo337612.lean` proves the answer to [MathOverflow question 337612](https://mathoverflow.net/questions/337612) in Lean 4 over Mathlib. A plane path of length $l$, parametrized by arclength, has average curvature at most 1 when its unit tangent turns by at most $s-t$ between parameters $t<s<t+\pi$. The least distance between the endpoints of such a path is $2\sin(l/2)$ for $0\le l\le 2\pi$ and $0$ for $l>2\pi$. The file states this answer as one `IsLeast` theorem and proves it in 169 lines without `sorry`; `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`.

Four more files prove Schur's comparison theorem, for a unit-speed curve in any real inner product space against a convex plane arc, and derive the lower bound above from it. They also prove that a `C²` unit-speed path with `‖γ''‖ ≤ 1` satisfies the angle condition of the question, and give a counterexample showing that the convexity conditions cannot both be dropped.

## Statement

```lean
def Admissible (l : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ 1 γ ∧
  (∀ t ∈ Set.Icc 0 l, ‖deriv γ t‖ = 1) ∧
  ∀ t ∈ Set.Icc 0 l, ∀ s ∈ Set.Icc 0 l, t < s → s < t + π →
    InnerProductGeometry.angle (deriv γ t) (deriv γ s) ≤ s - t

theorem main (l : ℝ) (hl : 0 ≤ l) :
    IsLeast {d | ∃ γ, Admissible l γ ∧ d = ‖γ l - γ 0‖}
      (if l ≤ 2 * π then 2 * Real.sin (l / 2) else 0)
```

`Admissible` uses one derivative and Mathlib's unoriented angle, with values in $[0,\pi]$, so the statement needs no curvature; Mathlib v4.37.0-rc1 does not define the curvature of a plane curve. The path is a $C^1$ map on all of $\mathbb{R}$, and the speed and angle conditions apply on $[0,l]$ only. `IsLeast S v` says that $v\in S$ and that $v$ is a lower bound of $S$, so `main` fixes the sharp value and not only a bound.

## Proof

The file has two parts, joined by `main` in 15 lines.

- **Attainment** (lines 52–108). `circ r` is the circle of radius $r$ parametrized by arclength. For $r\ge 1$ its tangents at $t<s<t+\pi$ meet at angle $(s-t)/r\le s-t$, so the circle is admissible. Radius 1 gives endpoint distance $2\sin(l/2)$ for $l\le 2\pi$; radius $l/(2\pi)$ closes up at $t=l$ and gives $0$ for $l>2\pi$.
- **Lower bound** (`lower_bound`, lines 110–148). This is Chern's projection argument for Schur's comparison theorem, the argument Kusner and Sullivan use for this bound in Lemma 5.1 of their 1998 paper. With $m=l/2$ and $u=\gamma'(m)$, the angle condition gives $\langle u,\gamma'(s)\rangle\ge\cos(s-m)$ on $[0,l]$ for $l<2\pi$, and integrating gives

  $$\lVert\gamma(l)-\gamma(0)\rVert\ \ge\ \langle u,\gamma(l)-\gamma(0)\rangle\ =\ \int_0^l\langle u,\gamma'(s)\rangle\,ds\ \ge\ \int_0^l\cos(s-m)\,ds\ =\ 2\sin(l/2).$$

  At $l=2\pi$ the bound is $2\sin\pi=0$.

## Schur's comparison theorem

`Formal/Schur.lean` (268 lines), `Formal/SchurCurvature.lean` (194 lines) and `Formal/SchurMO.lean` (116 lines) prove Schur's theorem in the form of Chern's proof. `Formal/SchurSharp.lean` (75 lines) proves `schur_fails_without_convexity`.

- **Comparison arc.** `ConvexArc L σ θ` says that `σ : ℝ → ℂ` has unit tangent `dir (θ s) = cos θ(s) + i sin θ(s)` on $[0,L]$, that $\theta$ is continuous and nondecreasing with $\theta(L)-\theta(0)\le 2\pi$, and that $\sigma$ lies on the right of the line through its chord. An arc that turns to the left and is convex together with its chord satisfies these conditions; the files take them as hypotheses.
- **Turning form** (`schur`). If the tangent of a unit-speed `C¹` curve $\gamma$ in a real inner product space turns by at most $\theta(s)-\theta(t)$ between $t\le s$ whenever $\theta(s)-\theta(t)\le\pi$, then $\lVert\sigma(L)-\sigma(0)\rVert\le\lVert\gamma(L)-\gamma(0)\rVert$:

  ```lean
  theorem schur {L : ℝ} (hL : 0 ≤ L) {σ : ℝ → ℂ} {θ : ℝ → ℝ} (hσ : ConvexArc L σ θ)
      {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγu : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1)
      (hturn : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, t ≤ s → θ s - θ t ≤ π →
        angle (deriv γ t) (deriv γ s) ≤ θ s - θ t) :
      ‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖
  ```

  The proof finds a point $s_0$ where $\sigma'(s_0)$ points along the chord (`ConvexArc.exists_parallel`) and integrates as in the lower bound above (`chern_core`).
- **Curvature forms.** `angle_le_length` bounds the angle between $u(t)$ and $u(x)$ by $\int_t^x\lVert u'\rVert$ for a `C¹` unit vector field $u$. With $u=\gamma'$ for a `C²` curve, `schur_of_totalCurvature` assumes $\int_t^s\lVert\gamma''\rVert\le\theta(s)-\theta(t)$ on every subarc, and `schur_of_curvature` assumes $\lVert\gamma''\rVert\le\theta'$ at every point.
- **MathOverflow 337612 again.** `convexArc_dir` shows that the unit circle is a `ConvexArc` on $[0,l]$ for $l\le 2\pi$, and `lower_bound_of_schur` gives $2\sin(l/2)\le\lVert\gamma(l)-\gamma(0)\rVert$ for every admissible path with $l\in[0,2\pi]$. `admissible_of_norm_deriv_deriv_le_one` proves that a unit-speed `C²` plane path with $\lVert\gamma''\rVert\le 1$ on $[0,l]$ is admissible.

## Build

The Lean version (v4.37.0-rc1) is pinned in `lean-toolchain`, and Mathlib is pinned to the tag of the same name in `lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib; `lake build` then checks `Formal/Mo337612.lean` and the Schur files. On an Apple M3 laptop (8 cores, 24 GB), with Mathlib's compiled files present, repeated builds of a clean checkout of `v1.1` took 12 to 13 s for `Formal.Mo337612` and 25 to 27 s for the three files `Schur`, `SchurCurvature` and `SchurMO`; `results/verification_v1.1.log` records the runs. To list the axioms:

```bash
printf 'import Formal\n#print axioms OMA.S_mo_337612.main\n#print axioms OMA.Schur.schur_of_curvature\n' | lake env lean --stdin
```

GitHub Actions runs `lake build` on every push (`.github/workflows/lean_action_ci.yml`).

## Scope

The theorems are known results; the files add machine-checked proofs of them. Every lemma is local to the files, and the comparison arc is stated in `ℂ`, so none of them is ready for Mathlib as it stands. The files do not formalize the extension of a $C^1$ path on $[0,l]$ to $\mathbb{R}$ along its end tangents. They do not prove that the conditions of `ConvexArc` characterize arcs that are convex together with their chords, and they do not prove the equality case of Schur's theorem.

## Sources

- MathOverflow question 337612. The asker's own answer, [answer 338192](https://mathoverflow.net/a/338192), argues for the bound when $l\le 2\pi$ from Lemmas 6.1 and 6.2 of S. Eriksson-Bique, D. Kirkpatrick and V. Polishchuk, "Discrete Dubins paths", [arXiv:1211.2365](https://arxiv.org/abs/1211.2365). Its chain of inequalities uses $2\sin(l/2)$ where $2\sin(l/4)$ is needed for each half; with that change it gives the answer's conclusion, which is correct.
- R. B. Kusner and J. M. Sullivan, "On distortion and thickness of knots", in *Topology and Geometry in Polymer Science*, IMA Vol. Math. Appl. 103, Springer, 1998, 67–76, [doi:10.1007/978-1-4612-1712-1_7](https://doi.org/10.1007/978-1-4612-1712-1_7), [arXiv:dg-ga/9702001](https://arxiv.org/abs/dg-ga/9702001). Lemma 5.1 states the bound for curves of curvature at most 1 and proves it by projecting onto the tangent at the arclength midpoint.
- L. E. Dubins, "On curves of minimal length with a constraint on average curvature, and with prescribed initial and terminal positions and tangents", *Amer. J. Math.* 79(3), 497–516, 1957, [doi:10.2307/2372560](https://doi.org/10.2307/2372560).
- A. Schur, "Über die Schwarzsche Extremaleigenschaft des Kreises unter den Kurven konstanter Krümmung", *Math. Ann.* 83, 143–148, 1921, [doi:10.1007/BF01464234](https://doi.org/10.1007/BF01464234).
- S.-S. Chern, "Curves and surfaces in Euclidean space", in *Studies in Global Geometry and Analysis*, MAA Studies in Mathematics 4, 1967, 16–56.
- J. M. Sullivan, "Curves of finite total curvature", Thm. 5.1, in *Discrete Differential Geometry*, Oberwolfach Seminars 38, Birkhäuser, 2008, [arXiv:math/0606007](https://arxiv.org/abs/math/0606007).

## Paper

G. E. Kang, "A Lean Proof of the Sharp Endpoint Bound for Plane Paths of Average Curvature at Most 1", Hexagon preprint [hexagon:2611.01391](https://hexagonmath.org/2611.01391), 2026. Line numbers in the paper refer to `Formal/Mo337612.lean` in this repository.

The `results/` folder holds the scripts and logs behind the evaluation of a second paper, on Schur's comparison theorem; see `results/README.md`.

## License

Apache License 2.0, the license of Mathlib. See `LICENSE`.
