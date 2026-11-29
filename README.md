# Sharp endpoint bound for plane paths of average curvature at most 1, in Lean 4

`Formal/Mo337612.lean` proves the answer to [MathOverflow question 337612](https://mathoverflow.net/questions/337612) in Lean 4 over Mathlib. A plane path of length $l$, parametrized by arclength, has average curvature at most 1 when its unit tangent turns by at most $s-t$ between parameters $t<s<t+\pi$. The least distance between the endpoints of such a path is $2\sin(l/2)$ for $0\le l\le 2\pi$ and $0$ for $l>2\pi$. The file states this answer as one `IsLeast` theorem and proves it in 169 lines without `sorry`; `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`.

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

## Build

The Lean version (v4.37.0-rc1) is pinned in `lean-toolchain`, and Mathlib is pinned to the tag of the same name in `lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib; `lake build` then checks `Formal/Mo337612.lean`, which took 12 s on an Apple M3 laptop (8 cores, 24 GB). To list the axioms:

```bash
printf 'import Formal\n#print axioms OMA.S_mo_337612.main\n' | lake env lean --stdin
```

GitHub Actions runs `lake build` on every push (`.github/workflows/lean_action_ci.yml`).

## Scope

The theorem is a known result; the file adds a machine-checked proof of it. Every lemma is local to the file and stated for the plane, so none of them is ready for Mathlib as it stands. The file does not formalize the extension of a $C^1$ path on $[0,l]$ to $\mathbb{R}$ along its end tangents, and it does not state that $\lVert\gamma''\rVert\le 1$ implies the angle condition for a $C^2$ unit-speed path.

## Sources

- MathOverflow question 337612. The asker's own answer, [answer 338192](https://mathoverflow.net/a/338192), argues for the bound when $l\le 2\pi$ from Lemmas 6.1 and 6.2 of S. Eriksson-Bique, D. Kirkpatrick and V. Polishchuk, "Discrete Dubins paths", [arXiv:1211.2365](https://arxiv.org/abs/1211.2365). Its chain of inequalities uses $2\sin(l/2)$ where $2\sin(l/4)$ is needed for each half; with that change it gives the answer's conclusion, which is correct.
- R. B. Kusner and J. M. Sullivan, "On distortion and thickness of knots", in *Topology and Geometry in Polymer Science*, IMA Vol. Math. Appl. 103, Springer, 1998, 67–76, [doi:10.1007/978-1-4612-1712-1_7](https://doi.org/10.1007/978-1-4612-1712-1_7), [arXiv:dg-ga/9702001](https://arxiv.org/abs/dg-ga/9702001). Lemma 5.1 states the bound for curves of curvature at most 1 and proves it by projecting onto the tangent at the arclength midpoint.
- L. E. Dubins, "On curves of minimal length with a constraint on average curvature, and with prescribed initial and terminal positions and tangents", *Amer. J. Math.* 79(3), 497–516, 1957, [doi:10.2307/2372560](https://doi.org/10.2307/2372560).
- A. Schur, "Über die Schwarzsche Extremaleigenschaft des Kreises unter den Kurven konstanter Krümmung", *Math. Ann.* 83, 143–148, 1921, [doi:10.1007/BF01464234](https://doi.org/10.1007/BF01464234).
- S.-S. Chern, "Curves and surfaces in Euclidean space", in *Studies in Global Geometry and Analysis*, MAA Studies in Mathematics 4, 1967, 16–56.
- J. M. Sullivan, "Curves of finite total curvature", Thm. 5.1, in *Discrete Differential Geometry*, Oberwolfach Seminars 38, Birkhäuser, 2008, [arXiv:math/0606007](https://arxiv.org/abs/math/0606007).

## Paper

G. E. Kang, "A Lean Proof of the Sharp Endpoint Bound for Plane Paths of Average Curvature at Most 1", arXiv identifier to be added. Line numbers in the paper refer to `Formal/Mo337612.lean` in this repository.

## License

Apache License 2.0, the license of Mathlib. See `LICENSE`.
