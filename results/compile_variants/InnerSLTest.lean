import Mathlib

/-!
# Endpoint distance of a path of average curvature at most 1 (MathOverflow 337612)

Source: https://mathoverflow.net/questions/337612

Source statement: "Let `γ` be a continuously differentiable path in the plane parametrized by its
arclength. We require that the average curvature of `γ` is at most 1, meaning that for all
`t < s < t + π` the angle between `γ'(t)` and `γ'(s)` is at most `s - t`. Suppose `γ` has length
`l`. We seek a lower bound on the euclidean distance `‖γ(l) - γ(0)‖` between its endpoints."

The question asks for a bound, so it is stated with its sharp answer: the least possible
distance is `2 sin (l / 2)` for `l ≤ 2π` (a unit-circle arc attains it) and `0` for `l > 2π`
(a closed circle of radius `l / (2π) ≥ 1` is admissible). The lower bound follows from Schur's
comparison theorem (Sullivan, arXiv:math/0606007, Thm 5.1) and is proved directly in the asker's
self-answer (MO answer 338192), using Lemmas 6.1–6.2 of Eriksson-Bique, Kirkpatrick, Polishchuk,
"Discrete Dubins Paths", arXiv:1211.2365.

Conventions:
* the plane is `EuclideanSpace ℝ (Fin 2)`;
* `γ` is given on all of `ℝ` and is `C¹` there; the conditions are imposed only on `[0, l]`.
  This loses nothing, since a `C¹` path on `[0, l]` extends to a `C¹` map on `ℝ` (continue it
  along its end tangents);
* "parametrized by arclength" is `‖γ'(t)‖ = 1` on `[0, l]`, so the length is `l`;
* the angle is `InnerProductGeometry.angle`, with values in `[0, π]`.

## Proof

*Attainment.* `circ r` is the arclength-parametrized circle of radius `r`. For `r ≥ 1` the angle
between its tangents at `t < s` is `(s - t) / r ≤ s - t`, so it is admissible for every `l`.
Radius `1` gives endpoint distance `2 sin (l / 2)`; radius `l / (2π)` closes up and gives `0`.

*Lower bound* (Chern's argument for Schur's theorem). Let `m = l / 2` and `u = γ'(m)`. For
`s ∈ [0, l]` we have `|s - m| < π` when `l < 2π`, so `∠(u, γ'(s)) ≤ |s - m|` and hence
`⟪u, γ'(s)⟫ ≥ cos (s - m)`. Integrating,
`‖γ l - γ 0‖ ≥ ⟪u, γ l - γ 0⟫ = ∫₀ˡ ⟪u, γ'(s)⟫ ≥ ∫₀ˡ cos (s - m) = 2 sin (l / 2)`.
The case `l = 2π` is trivial since the bound is `0`.
-/

namespace OMA.S_mo_337612

open Real InnerProductGeometry RealInnerProductSpace

/-- `γ` is an arclength-parametrized `C¹` plane path on `[0, l]` of average curvature at most 1. -/
def Admissible (l : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ 1 γ ∧
  (∀ t ∈ Set.Icc 0 l, ‖deriv γ t‖ = 1) ∧
  ∀ t ∈ Set.Icc 0 l, ∀ s ∈ Set.Icc 0 l, t < s → s < t + π →
    InnerProductGeometry.angle (deriv γ t) (deriv γ s) ≤ s - t

local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

lemma inner_e (a b c d : ℝ) : ⟪a • e₀ + b • e₁, c • e₀ + d • e₁⟫ = a * c + b * d := by
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left]
  ring

lemma norm_e_sq (a b : ℝ) : ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e]; ring

/-- The circle of radius `r` centred at the origin, parametrized by arclength. -/
noncomputable def circ (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (r * cos (t / r)) • e₀ + (r * sin (t / r)) • e₁

lemma hasDerivAt_circ {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (circ r) ((-sin (t / r)) • e₀ + cos (t / r) • e₁) t := by
  have h1 : HasDerivAt (fun t => t / r) (1 / r) t := (hasDerivAt_id t).div_const r
  have hc := (h1.cos.const_mul r).smul_const e₀
  have hs := (h1.sin.const_mul r).smul_const e₁
  convert hc.add hs using 2 <;> first | rfl | field_simp

lemma circ_admissible {r : ℝ} (hr : 1 ≤ r) (l : ℝ) : Admissible l (circ r) := by
  have hr0 : r ≠ 0 := by positivity
  have hd : ∀ t, deriv (circ r) t = (-sin (t / r)) • e₀ + cos (t / r) • e₁ :=
    fun t => (hasDerivAt_circ hr0 t).deriv
  have hu : ∀ x, ‖deriv (circ r) x‖ = 1 := fun x => by
    have h := norm_e_sq (-sin (x / r)) (cos (x / r))
    rw [← hd, neg_sq, sin_sq_add_cos_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])
  refine ⟨?_, fun t _ => hu t, fun t _ s _ hts hst => ?_⟩
  · unfold circ; fun_prop
  · have hpos : 0 ≤ (s - t) / r := div_nonneg (by linarith) (by linarith)
    have hle : (s - t) / r ≤ s - t := div_le_self (by linarith) hr
    have hcos : ⟪deriv (circ r) t, deriv (circ r) s⟫ = cos ((s - t) / r) := by
      rw [hd, hd, inner_e, sub_div, cos_sub]; ring
    rw [angle, hcos, hu, hu, mul_one, div_one, arccos_cos hpos (by linarith)]
    exact hle

lemma circ_one_dist {l : ℝ} (hl : 0 ≤ l) (h2 : l ≤ 2 * π) :
    ‖circ 1 l - circ 1 0‖ = 2 * sin (l / 2) := by
  have hs : 0 ≤ sin (l / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : circ 1 l - circ 1 0 = (cos l - 1) • e₀ + sin l • e₁ := by
    simp only [circ, div_one, one_mul, cos_zero, sin_zero, zero_smul, add_zero, one_smul]
    rw [sub_smul, one_smul]; abel
  rw [key]
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_e_sq]
  have hl2 : l = 2 * (l / 2) := by ring
  rw [hl2, cos_two_mul, sin_two_mul, ← hl2]
  nlinarith [sin_sq_add_cos_sq (l / 2)]

lemma circ_closed {l : ℝ} (hl : 2 * π < l) :
    ‖circ (l / (2 * π)) l - circ (l / (2 * π)) 0‖ = 0 := by
  have hl0 : l ≠ 0 := (by linarith [pi_pos] : 0 < l).ne'
  have : l / (l / (2 * π)) = 2 * π := by field_simp
  simp [circ, this]

lemma lower_bound {l : ℝ} (hl : 0 ≤ l) (hl2 : l < 2 * π) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Admissible l γ) : 2 * sin (l / 2) ≤ ‖γ l - γ 0‖ := by
  obtain ⟨hC, hunit, hang⟩ := hγ
  set m := l / 2 with hm_def
  set u := deriv γ m
  have hm : m ∈ Set.Icc 0 l := ⟨by positivity, by linarith⟩
  have hu : ‖u‖ = 1 := hunit m hm
  have hdiff : Differentiable ℝ γ := hC.differentiable one_ne_zero
  have hcont : Continuous (deriv γ) := hC.continuous_deriv le_rfl
  have key : ∀ s ∈ Set.Icc 0 l, cos (s - m) ≤ ⟪u, deriv γ s⟫ := by
    intro s hs
    have hs1 : ‖deriv γ s‖ = 1 := hunit s hs
    have hab : |s - m| < π := by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have hangle : angle u (deriv γ s) ≤ |s - m| := by
      rcases lt_trichotomy m s with h | h | h
      · rw [abs_of_pos (sub_pos.2 h)]
        exact hang m hm s hs h (by linarith [(abs_lt.1 hab).2, abs_of_pos (sub_pos.2 h)])
      · rw [← h, sub_self, abs_zero, angle_self (norm_ne_zero_iff.1 (by rw [hu]; norm_num))]
      · rw [abs_of_neg (sub_neg.2 h), neg_sub, angle_comm]
        exact hang s hs m hm h (by linarith [(abs_lt.1 hab).1])
    have := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hab.le hangle
    rwa [cos_abs, cos_angle, hu, hs1, mul_one, div_one] at this
  have hftc : ∫ s in (0 : ℝ)..l, ⟪u, deriv γ s⟫ = ⟪u, γ l⟫ - ⟪u, γ 0⟫ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ⟪u, γ x⟫)
      (fun s _ => ?_) ?_
    · simpa using ((innerSL ℝ u).hasFDerivAt (x := γ s)).comp_hasDerivAt s (hdiff s).hasDerivAt
    · exact (continuous_const.inner hcont).intervalIntegrable _ _
  have hcos : ∫ s in (0 : ℝ)..l, cos (s - m) = 2 * sin (l / 2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => cos x), integral_cos, hm_def]
    rw [show l - l / 2 = l / 2 by ring, zero_sub, sin_neg]; ring
  have hmono : ∫ s in (0 : ℝ)..l, cos (s - m) ≤ ∫ s in (0 : ℝ)..l, ⟪u, deriv γ s⟫ :=
    intervalIntegral.integral_mono_on hl (by apply Continuous.intervalIntegrable; fun_prop)
      ((continuous_const.inner hcont).intervalIntegrable _ _) key
  calc 2 * sin (l / 2) = ∫ s in (0 : ℝ)..l, cos (s - m) := hcos.symm
    _ ≤ ∫ s in (0 : ℝ)..l, ⟪u, deriv γ s⟫ := hmono
    _ = ⟪u, γ l - γ 0⟫ := by rw [hftc, inner_sub_right]
    _ ≤ ‖u‖ * ‖γ l - γ 0‖ := real_inner_le_norm _ _
    _ = ‖γ l - γ 0‖ := by rw [hu, one_mul]

/-- **MO 337612.** Among admissible paths of length `l ≥ 0`, the least endpoint distance is
`2 sin (l / 2)` when `l ≤ 2π`, and `0` when `l > 2π`. -/
theorem main (l : ℝ) (hl : 0 ≤ l) :
    IsLeast {d | ∃ γ, Admissible l γ ∧ d = ‖γ l - γ 0‖}
      (if l ≤ 2 * π then 2 * Real.sin (l / 2) else 0) := by
  constructor
  · split_ifs with h
    · exact ⟨circ 1, circ_admissible le_rfl l, (circ_one_dist hl h).symm⟩
    · rw [not_le] at h
      refine ⟨circ (l / (2 * π)), circ_admissible ?_ l, (circ_closed h).symm⟩
      rw [le_div_iff₀ (by positivity)]; linarith
  · rintro d ⟨γ, hγ, rfl⟩
    split_ifs with h
    · rcases h.lt_or_eq with h | h
      · exact lower_bound hl h hγ
      · rw [h, show 2 * π / 2 = π by ring, sin_pi, mul_zero]; exact norm_nonneg _
    · exact norm_nonneg _

end OMA.S_mo_337612

