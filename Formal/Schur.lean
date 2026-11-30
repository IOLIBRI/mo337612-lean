import Mathlib

/-!
# Schur's comparison theorem

Schur's comparison theorem (A. Schur, Math. Ann. 83 (1921); S.-S. Chern, *Curves and surfaces in
Euclidean space* (1967), p. 36; J. M. Sullivan, arXiv:math/0606007, Thm 5.1) says: if a curve `γ`
turns less than a plane arc `σ` of the same length that is convex together with its chord, then
the endpoints of `γ` are at least as far apart as those of `σ`.

This file states the turning of a curve through the angles between its unit tangents, so it needs
no curvature: Mathlib does not define the curvature of a curve.

## Main results

* `chern_core`: Chern's projection argument in any real inner product spaces. If the tangent of
  `σ` at `s₀` points along the chord of `σ`, and the tangent of `γ` turns away from `γ'(s₀)` by at
  most the angle by which the tangent of `σ` turns away from `σ'(s₀)`, then
  `‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖`.
-/

namespace OMA.Schur

open Real InnerProductGeometry RealInnerProductSpace Set

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The fundamental theorem of calculus for `⟪u, γ'⟫`. -/
lemma integral_inner_deriv {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (u : E) (L : ℝ) :
    ∫ s in (0 : ℝ)..L, ⟪u, deriv γ s⟫ = ⟪u, γ L - γ 0⟫ := by
  have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hcont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ⟪u, γ x⟫)
    (fun s _ => ?_) ((continuous_const.inner hcont).intervalIntegrable _ _), inner_sub_right]
  simpa using (hasDerivAt_const s u).inner ℝ (hdiff s).hasDerivAt

/-- **Chern's argument.** Let `γ` and `σ` be unit-speed `C¹` curves on `[0, L]`. Suppose the
tangent of `σ` at `s₀` points along the chord `σ L - σ 0`, and for every `s` the angle between
`γ'(s₀)` and `γ'(s)` is at most the angle between `σ'(s₀)` and `σ'(s)`. Then the chord of `γ` is
at least as long as the chord of `σ`. -/
theorem chern_core {L : ℝ} (hL : 0 ≤ L) {γ : ℝ → E} {σ : ℝ → F}
    (hγ : ContDiff ℝ 1 γ) (hσ : ContDiff ℝ 1 σ)
    (hγu : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1) (hσu : ∀ s ∈ Icc 0 L, ‖deriv σ s‖ = 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 L)
    (hpar : ⟪deriv σ s₀, σ L - σ 0⟫ = ‖σ L - σ 0‖)
    (hang : ∀ s ∈ Icc 0 L,
      angle (deriv γ s₀) (deriv γ s) ≤ angle (deriv σ s₀) (deriv σ s)) :
    ‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖ := by
  have key : ∀ s ∈ Icc 0 L, ⟪deriv σ s₀, deriv σ s⟫ ≤ ⟪deriv γ s₀, deriv γ s⟫ := by
    intro s hs
    have h := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) (hang s hs)
    simpa only [cos_angle, hγu s₀ hs₀, hγu s hs, hσu s₀ hs₀, hσu s hs, mul_one, div_one] using h
  have hmono : ∫ s in (0 : ℝ)..L, ⟪deriv σ s₀, deriv σ s⟫ ≤
      ∫ s in (0 : ℝ)..L, ⟪deriv γ s₀, deriv γ s⟫ := intervalIntegral.integral_mono_on hL
    ((continuous_const.inner (hσ.continuous_deriv le_rfl)).intervalIntegrable _ _)
    ((continuous_const.inner (hγ.continuous_deriv le_rfl)).intervalIntegrable _ _) key
  rw [integral_inner_deriv hσ, integral_inner_deriv hγ] at hmono
  calc ‖σ L - σ 0‖ = ⟪deriv σ s₀, σ L - σ 0⟫ := hpar.symm
    _ ≤ ⟪deriv γ s₀, γ L - γ 0⟫ := hmono
    _ ≤ ‖deriv γ s₀‖ * ‖γ L - γ 0‖ := real_inner_le_norm _ _
    _ = ‖γ L - γ 0‖ := by rw [hγu s₀ hs₀, one_mul]

/-! ### Convex plane arcs

The comparison arc lives in `ℂ`, viewed as the real plane, where `dir a = cos a + i sin a` is the
unit vector of angle `a`. -/

/-- The unit vector of angle `a` in the plane `ℂ`. -/
noncomputable def dir (a : ℝ) : ℂ := ⟨cos a, sin a⟩

lemma inner_dir_left (a : ℝ) (z : ℂ) : ⟪dir a, z⟫ = cos a * z.re + sin a * z.im := by
  rw [Complex.inner]; simp [dir]; ring

lemma inner_dir (a b : ℝ) : ⟪dir a, dir b⟫ = cos (a - b) := by
  rw [inner_dir_left, cos_sub]; simp [dir]

lemma norm_dir (a : ℝ) : ‖dir a‖ = 1 := by
  have h : ‖dir a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dir, sub_self, cos_zero]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])

lemma angle_dir {a b : ℝ} (h : |a - b| ≤ π) : angle (dir a) (dir b) = |a - b| := by
  rw [angle, inner_dir, norm_dir, norm_dir, mul_one, div_one, ← cos_abs,
    arccos_cos (abs_nonneg _) h]

/-- `σ` is a unit-speed `C¹` arc in the plane `ℂ` on `[0, L]` whose unit tangent is `dir (θ s)`,
with `θ` continuous and nondecreasing on `[0, L]`, turning by at most `2π`, and `σ` lies on the
right of the line through its chord, seen from `σ 0` towards `σ L`. An arc that turns to the left
and is convex together with its chord satisfies these conditions. -/
structure ConvexArc (L : ℝ) (σ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 σ
  deriv_eq : ∀ s ∈ Icc 0 L, deriv σ s = dir (θ s)
  continuousOn : ContinuousOn θ (Icc 0 L)
  monotoneOn : MonotoneOn θ (Icc 0 L)
  turn_le : θ L - θ 0 ≤ 2 * π
  right_of_chord : ∀ s ∈ Icc 0 L,
    (σ L - σ 0).re * (σ s - σ 0).im - (σ L - σ 0).im * (σ s - σ 0).re ≤ 0

/-- At a maximum of `f` on the segment from `a` to `b`, the derivative of `f` at `a` does not
point into the segment. -/
lemma mul_deriv_nonpos_of_isMaxOn {f : ℝ → ℝ} {a b d : ℝ} (hf : HasDerivAt f d a)
    (h : IsMaxOn f (segment ℝ a b) a) : (b - a) * d ≤ 0 := by
  have := h.isLocalMaxOn.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset subset_rfl)
  simpa [mul_comm] using this

/-- **Chern's parallel tangent.** A convex arc with distinct endpoints has a point `s₀` where its
tangent points along its chord, and its tangent angle stays within `π` of `θ s₀`. -/
lemma ConvexArc.exists_parallel {L : ℝ} {σ : ℝ → ℂ} {θ : ℝ → ℝ} (h : ConvexArc L σ θ)
    (hL : 0 ≤ L) (hc : σ L ≠ σ 0) :
    ∃ s₀ ∈ Icc 0 L, ⟪deriv σ s₀, σ L - σ 0⟫ = ‖σ L - σ 0‖ ∧
      ∀ s ∈ Icc 0 L, |θ s - θ s₀| ≤ π := by
  have hc0 : σ L - σ 0 ≠ 0 := sub_ne_zero.2 hc
  have hcpos : 0 < ‖σ L - σ 0‖ := norm_pos_iff.2 hc0
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hLm : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hLpos : 0 < L := by
    rcases hL.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (by rw [← h']) hc
  have hθ0L : θ 0 ≤ θ L := h.monotoneOn h0 hLm hL
  -- The angle `α` of the chord, normalized to `[θ 0, θ 0 + 2π)`.
  obtain ⟨α, hαI, n, hn⟩ : ∃ α ∈ Ico (θ 0) (θ 0 + 2 * π), ∃ n : ℤ,
      α = Complex.arg (σ L - σ 0) - n * (2 * π) :=
    ⟨toIcoMod two_pi_pos (θ 0) (Complex.arg (σ L - σ 0)), toIcoMod_mem_Ico _ _ _,
      toIcoDiv two_pi_pos (θ 0) (Complex.arg (σ L - σ 0)),
      by linarith [self_sub_toIcoMod_eq_mul two_pi_pos (θ 0) (Complex.arg (σ L - σ 0))]⟩
  have hre : (σ L - σ 0).re = ‖σ L - σ 0‖ * cos α := by
    rw [hn, cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg]
  have him : (σ L - σ 0).im = ‖σ L - σ 0‖ * sin α := by
    rw [hn, sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg]
  have hpar : ⟪dir α, σ L - σ 0⟫ = ‖σ L - σ 0‖ := by
    rw [inner_dir_left, hre, him]; nlinarith [sin_sq_add_cos_sq α]
  -- `F s` is the signed distance of `σ s` to the left of the chord line, up to a constant.
  set ν : ℂ := ⟨-sin α, cos α⟩ with hν
  have inner_ν : ∀ z : ℂ, ⟪ν, z⟫ = cos α * z.im - sin α * z.re := fun z => by
    rw [Complex.inner]; simp [hν]; ring
  set F : ℝ → ℝ := fun s => ⟪ν, σ s⟫ with hF
  have hdiff : Differentiable ℝ σ := h.contDiff.differentiable one_ne_zero
  have hFd : ∀ s, HasDerivAt F ⟪ν, deriv σ s⟫ s := fun s => by
    have := (hasDerivAt_const s ν).inner ℝ (hdiff s).hasDerivAt
    simp only [inner_zero_left, add_zero] at this
    exact this
  have hFd' : ∀ s ∈ Icc 0 L, ⟪ν, deriv σ s⟫ = sin (θ s - α) := fun s hs => by
    rw [h.deriv_eq s hs, inner_ν, sin_sub]; simp [dir]; ring
  have hFle : ∀ s ∈ Icc 0 L, F s ≤ F 0 := fun s hs => by
    have := h.right_of_chord s hs
    rw [hre, him] at this
    have h2 : ‖σ L - σ 0‖ * ⟪ν, σ s - σ 0⟫ ≤ 0 := by rw [inner_ν]; linarith
    have h3 : ⟪ν, σ s - σ 0⟫ ≤ 0 := nonpos_of_mul_nonpos_right h2 hcpos
    simp only [hF]; rw [inner_sub_right] at h3; linarith
  have hFL : F L = F 0 := by
    have : ⟪ν, σ L - σ 0⟫ = 0 := by rw [inner_ν, hre, him]; ring
    simp only [hF]; rw [inner_sub_right] at this; linarith
  have hmax0 : IsMaxOn F (Icc 0 L) 0 := fun s hs => hFle s hs
  have hmaxL : IsMaxOn F (Icc 0 L) L := fun s hs => by change F s ≤ F L; rw [hFL]; exact hFle s hs
  -- The tangent enters the right side at `σ 0` and leaves it at `σ L`.
  have hsin0 : sin (θ 0 - α) ≤ 0 := by
    have := mul_deriv_nonpos_of_isMaxOn (hFd 0) (b := L) (by rwa [segment_eq_Icc hL])
    rw [hFd' 0 h0] at this; nlinarith
  have hsinL : 0 ≤ sin (θ L - α) := by
    have := mul_deriv_nonpos_of_isMaxOn (hFd L) (b := 0)
      (by rwa [segment_symm, segment_eq_Icc hL])
    rw [hFd' L hLm] at this; nlinarith
  have hα1 : α - θ 0 ≤ π := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : 0 < sin (α - θ 0 - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hαI.2])
    rw [sin_sub_pi, show α - θ 0 = -(θ 0 - α) by ring, sin_neg] at h1
    linarith
  -- The chord angle lies between `θ L - π` and `θ L`.
  have hαL : α ≤ θ L ∧ θ L - α ≤ π := by
    by_cases hneg : θ L - α < 0
    · exfalso
      have hx : θ L - α = -π := by
        by_contra hne
        have := sin_neg_of_neg_of_neg_pi_lt hneg
          (lt_of_le_of_ne (by linarith [hαI.1]) (Ne.symm hne))
        linarith
      have hconst : ∀ s ∈ Icc 0 L, θ s = θ 0 := fun s hs =>
        le_antisymm (by linarith [h.monotoneOn hs hLm hs.2]) (h.monotoneOn h0 hs hs.1)
      have h2 : ∫ s in (0 : ℝ)..L, ⟪dir α, deriv σ s⟫ = ∫ _ in (0 : ℝ)..L, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hL] at hs
        rw [h.deriv_eq s hs, inner_dir, hconst s hs, show α - θ 0 = π by linarith, cos_pi]
      rw [integral_inner_deriv h.contDiff, intervalIntegral.integral_const, hpar] at h2
      simp at h2
      linarith
    by_cases hbig : π < θ L - α
    · exfalso
      have hx : θ L - α = 2 * π := by
        by_contra hne
        have hlt : θ L - α < 2 * π :=
          lt_of_le_of_ne (by linarith [h.turn_le, hαI.1]) hne
        have := sin_pos_of_pos_of_lt_pi (x := θ L - α - π) (by linarith) (by linarith)
        rw [sin_sub_pi] at this
        linarith
      have hα0 : α = θ 0 := by linarith [h.turn_le, hαI.1]
      -- The tangent turns from `α` to `α + π` without leaving the left half-turn, so `F` grows.
      obtain ⟨s₁, hs₁, hθs₁⟩ : θ 0 + π ∈ θ '' Icc 0 L :=
        intermediate_value_Icc hL h.continuousOn ⟨by linarith [pi_pos], by linarith⟩
      obtain ⟨s₂, hs₂, hθs₂⟩ : θ 0 + π / 2 ∈ θ '' Icc 0 L :=
        intermediate_value_Icc hL h.continuousOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have h21 : s₂ < s₁ := by
        by_contra hcon
        rw [not_lt] at hcon
        have := h.monotoneOn hs₁ hs₂ hcon
        linarith [pi_pos]
      have h02 : 0 < s₂ := by
        rcases hs₂.1.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hθs₂; linarith [pi_pos]
      have hsub : Icc 0 s₁ ⊆ Icc 0 L := Icc_subset_Icc le_rfl hs₁.2
      have hmono : MonotoneOn F (Icc 0 s₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁)
          (fun s _ => (hFd s).continuousAt.continuousWithinAt)
          (fun s _ => (hFd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        have hsI : s ∈ Icc 0 L := hsub (Ioo_subset_Icc_self hs)
        rw [(hFd s).deriv, hFd' s hsI]
        apply sin_nonneg_of_nonneg_of_le_pi
        · linarith [h.monotoneOn h0 hsI hs.1.le]
        · linarith [h.monotoneOn hsI hs₁ hs.2.le]
      have hF2 : F s₂ = F 0 :=
        le_antisymm (hFle s₂ hs₂) (hmono ⟨le_rfl, (h02.trans h21).le⟩ ⟨h02.le, h21.le⟩ h02.le)
      have hmax2 : IsLocalMax F s₂ := by
        refine IsMaxOn.isLocalMax (fun s hs => ?_) (Icc_mem_nhds h02 (lt_of_lt_of_le h21 hs₁.2))
        change F s ≤ F s₂; rw [hF2]; exact hFle s hs
      have := hmax2.hasDerivAt_eq_zero (hFd s₂)
      rw [hFd' s₂ hs₂, hθs₂, hα0, show θ 0 + π / 2 - θ 0 = π / 2 by ring, sin_pi_div_two] at this
      norm_num at this
    rw [not_lt] at hneg hbig
    exact ⟨by linarith, hbig⟩
  -- The parallel point.
  obtain ⟨s₀, hs₀, hθs₀⟩ : α ∈ θ '' Icc 0 L :=
    intermediate_value_Icc hL h.continuousOn ⟨hαI.1, hαL.1⟩
  refine ⟨s₀, hs₀, by rw [h.deriv_eq s₀ hs₀, hθs₀, hpar], fun s hs => ?_⟩
  rw [hθs₀, abs_le]
  constructor
  · linarith [h.monotoneOn h0 hs hs.1]
  · linarith [h.monotoneOn hs hLm hs.2, hαL.2]

/-- **Schur's comparison theorem.** Let `σ` be a convex plane arc of length `L` with tangent angle
`θ`, and let `γ` be a unit-speed `C¹` curve of length `L` in any real inner product space. If the
tangent of `γ` turns by at most `θ s - θ t` between `t ≤ s` whenever `θ s - θ t ≤ π`, then the
endpoints of `γ` are at least as far apart as those of `σ`. -/
theorem schur {L : ℝ} (hL : 0 ≤ L) {σ : ℝ → ℂ} {θ : ℝ → ℝ} (hσ : ConvexArc L σ θ)
    {γ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hγu : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1)
    (hturn : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, t ≤ s → θ s - θ t ≤ π →
      angle (deriv γ t) (deriv γ s) ≤ θ s - θ t) :
    ‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖ := by
  by_cases hc : σ L = σ 0
  · rw [hc, sub_self, norm_zero]; exact norm_nonneg _
  obtain ⟨s₀, hs₀, hpar, hπ⟩ := hσ.exists_parallel hL hc
  refine chern_core hL hγ hσ.contDiff hγu (fun s hs => by rw [hσ.deriv_eq s hs, norm_dir]) hs₀
    hpar fun s hs => ?_
  have hπ' : |θ s₀ - θ s| ≤ π := by rw [abs_sub_comm]; exact hπ s hs
  rw [hσ.deriv_eq s₀ hs₀, hσ.deriv_eq s hs, angle_dir hπ']
  rcases le_total s₀ s with hle | hle
  · have hθ := hσ.monotoneOn hs₀ hs hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hθ)]
    exact hturn s₀ hs₀ s hs hle (le_trans (le_abs_self _) (hπ s hs))
  · have hθ := hσ.monotoneOn hs hs₀ hle
    rw [abs_of_nonneg (sub_nonneg.2 hθ), angle_comm]
    exact hturn s hs s₀ hs₀ hle (le_trans (le_abs_self _) hπ')

end OMA.Schur
