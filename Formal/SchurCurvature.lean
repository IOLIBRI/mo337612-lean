import Formal.Schur

/-!
# Schur's comparison theorem with curvature

For a unit-speed `C²` curve `γ`, the curvature is `‖γ''‖`, and the angle between `γ'(t)` and
`γ'(s)` is at most the length `∫ₜˢ ‖γ''‖` of the path of the unit tangent on the sphere
(`angle_le_length`). With this bound, `schur` gives Schur's theorem in its curvature forms:

* `schur_of_totalCurvature`: the total curvature of `γ` on every subarc `[t, s]` is at most
  `θ s - θ t`, the turning of the convex arc `σ` on `[t, s]` (Sullivan, arXiv:math/0606007,
  Thm 5.1);
* `schur_of_curvature`: the curvature of `γ` is at most the curvature `θ'` of `σ` at every point
  (Schur 1921, Chern 1967).
-/

namespace OMA.Schur

open Real InnerProductGeometry RealInnerProductSpace Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `C¹` unit vector field on `[0, L]` is orthogonal to its derivative there. -/
lemma inner_deriv_eq_zero {u : ℝ → E} (hu : ContDiff ℝ 1 u) {L : ℝ}
    (hnorm : ∀ x ∈ Icc 0 L, ‖u x‖ = 1) (hL : 0 < L) {y : ℝ} (hy : y ∈ Icc 0 L) :
    ⟪u y, deriv u y⟫ = 0 := by
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hcont : Continuous fun y => ⟪u y, deriv u y⟫ :=
    hu.continuous.inner (hu.continuous_deriv le_rfl)
  have hsub : Ioo 0 L ⊆ {y | ⟪u y, deriv u y⟫ = 0} := by
    intro y hy
    have h1 := (hdiff y).hasDerivAt.norm_sq
    have h2 : HasDerivAt (fun x => ‖u x‖ ^ 2) 0 y := by
      apply (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
      rw [hnorm x (Ioo_subset_Icc_self hx), one_pow]
    have := h1.unique h2
    change ⟪u y, deriv u y⟫ = 0
    linarith
  have hclosed : IsClosed {y | ⟪u y, deriv u y⟫ = 0} := isClosed_eq hcont continuous_const
  have := hclosed.closure_subset_iff.2 hsub
  rw [closure_Ioo hL.ne] at this
  exact this hy

/-- **Angle and length, cosine form.** Let `u` be a `C¹` unit vector field on `[0, L]`. If the
length `∫ₜˣ ‖u'‖` of its path from `t` to `x` is at most `π`, then the cosine of this length is
at most `⟪u t, u x⟫`. -/
lemma cos_le_inner_of_length {u : ℝ → E} (hu : ContDiff ℝ 1 u) {L : ℝ}
    (hnorm : ∀ x ∈ Icc 0 L, ‖u x‖ = 1) {t x : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) (hxL : x ≤ L)
    (hπ : ∫ y in t..x, ‖deriv u y‖ ≤ π) :
    cos (∫ y in t..x, ‖deriv u y‖) ≤ ⟪u t, u x⟫ := by
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hcn : Continuous fun y => ‖deriv u y‖ := (hu.continuous_deriv le_rfl).norm
  have hut : ‖u t‖ = 1 := hnorm t ⟨ht, htx.trans hxL⟩
  have hux : ‖u x‖ = 1 := hnorm x ⟨ht.trans htx, hxL⟩
  set Λ : ℝ → ℝ := fun y => ∫ z in t..y, ‖deriv u z‖ with hΛ
  have hΛd : ∀ y, HasDerivAt Λ ‖deriv u y‖ y := fun y =>
    (hcn.integral_hasStrictDerivAt t y).hasDerivAt
  have hΛmono : Monotone Λ := monotone_of_deriv_nonneg (fun y => (hΛd y).differentiableAt)
    fun y => by rw [(hΛd y).deriv]; exact norm_nonneg _
  have hΛt : Λ t = 0 := intervalIntegral.integral_same
  have hgd : ∀ y, HasDerivAt (fun y => ⟪u t, u y⟫) ⟪u t, deriv u y⟫ y := fun y => by
    have := (hasDerivAt_const y (u t)).inner ℝ (hdiff y).hasDerivAt
    simp only [inner_zero_left, add_zero] at this
    exact this
  have hinner : |⟪u t, u x⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (u t) (u x); rwa [hut, hux, one_mul] at this
  rcases hπ.lt_or_eq with hlt | heq
  swap
  · have heq' : Λ x = π := heq
    change cos (Λ x) ≤ _
    rw [heq', cos_pi]; linarith [neg_abs_le ⟪u t, u x⟫]
  -- For `ε > 0`, the barrier `cos (Λ y + ε (y - t + 1))` stays below `⟪u t, u y⟫`.
  have key : ∀ ε : ℝ, 0 < ε → Λ x + ε * (x - t + 1) < π →
      cos (Λ x + ε * (x - t + 1)) ≤ ⟪u t, u x⟫ := by
    intro ε hε hεπ
    have hφd : ∀ y, HasDerivAt (fun y => Λ y + ε * (y - t + 1)) (‖deriv u y‖ + ε) y :=
      fun y => by
        have h := (hΛd y).add ((((hasDerivAt_id' y).sub_const t).add_const 1).const_mul ε)
        convert h using 1; ring
    have hBd : ∀ y, HasDerivAt (fun y => -cos (Λ y + ε * (y - t + 1)))
        (sin (Λ y + ε * (y - t + 1)) * (‖deriv u y‖ + ε)) y := fun y => by
      have h := ((hφd y).cos).neg
      convert h using 1; ring
    have hcmp := image_le_of_deriv_right_lt_deriv_boundary' (a := t) (b := x)
      (f := fun y => -⟪u t, u y⟫) (f' := fun y => -⟪u t, deriv u y⟫)
      (B := fun y => -cos (Λ y + ε * (y - t + 1)))
      (B' := fun y => sin (Λ y + ε * (y - t + 1)) * (‖deriv u y‖ + ε))
      (fun y _ => (hgd y).neg.continuousAt.continuousWithinAt)
      (fun y _ => (hgd y).neg.hasDerivWithinAt)
      (by
        simp only [hΛt, sub_self, zero_add, mul_one, real_inner_self_eq_norm_sq, hut, one_pow]
        linarith [cos_le_one ε])
      (fun y _ => (hBd y).continuousAt.continuousWithinAt)
      (fun y _ => (hBd y).hasDerivWithinAt)
      (by
        intro y hy heq
        have hyL : y ∈ Icc 0 L := ⟨ht.trans hy.1, hy.2.le.trans hxL⟩
        have hLpos : 0 < L := lt_of_le_of_lt (ht.trans hy.1) (hy.2.trans_le hxL)
        have horth := inner_deriv_eq_zero hu hnorm hLpos hyL
        have hc : ⟪u t, u y⟫ = cos (Λ y + ε * (y - t + 1)) := by linarith
        have hφpos : 0 < Λ y + ε * (y - t + 1) := by
          have := hΛmono hy.1; rw [hΛt] at this
          nlinarith [hy.1]
        have hφlt : Λ y + ε * (y - t + 1) < π := by
          have := hΛmono hy.2.le
          nlinarith [hy.2]
        have hsin := sin_pos_of_pos_of_lt_pi hφpos hφlt
        have hw : ⟪u t, deriv u y⟫ = ⟪u t - ⟪u t, u y⟫ • u y, deriv u y⟫ := by
          rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
        have hwn : ‖u t - ⟪u t, u y⟫ • u y‖ ^ 2 = sin (Λ y + ε * (y - t + 1)) ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs, hnorm y hyL, hut, hc]
          nlinarith [sin_sq_add_cos_sq (Λ y + ε * (y - t + 1))]
        have hwn' : ‖u t - ⟪u t, u y⟫ • u y‖ = sin (Λ y + ε * (y - t + 1)) :=
          (pow_left_inj₀ (norm_nonneg _) hsin.le two_ne_zero).1 hwn
        have hcs := abs_real_inner_le_norm (u t - ⟪u t, u y⟫ • u y) (deriv u y)
        rw [hwn'] at hcs
        change -⟪u t, deriv u y⟫ < sin (Λ y + ε * (y - t + 1)) * (‖deriv u y‖ + ε)
        rw [hw]
        nlinarith [neg_le_abs ⟪u t - ⟪u t, u y⟫ • u y, deriv u y⟫, mul_pos hsin hε])
      ⟨htx, le_rfl⟩
    linarith
  -- Let `ε → 0`.
  have hcontε : Continuous fun ε : ℝ => cos (Λ x + ε * (x - t + 1)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => cos (Λ x + ε * (x - t + 1))) (𝓝[>] 0) (𝓝 (cos (Λ x))) := by
    have := hcontε.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hden : (0 : ℝ) < x - t + 1 := by linarith
  have hδ : 0 < (π - Λ x) / (x - t + 1) := div_pos (by linarith) hden
  change cos (Λ x) ≤ _
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  refine key ε hε.1 ?_
  have := (lt_div_iff₀ hden).1 hε.2
  linarith

/-- **Angle and length.** Let `u` be a `C¹` unit vector field on `[0, L]`. If the length
`∫ₜˣ ‖u'‖` of its path from `t` to `x` is at most `π`, then the angle between `u t` and `u x` is
at most this length. -/
lemma angle_le_length {u : ℝ → E} (hu : ContDiff ℝ 1 u) {L : ℝ}
    (hnorm : ∀ x ∈ Icc 0 L, ‖u x‖ = 1) {t x : ℝ} (ht : 0 ≤ t) (htx : t ≤ x) (hxL : x ≤ L)
    (hπ : ∫ y in t..x, ‖deriv u y‖ ≤ π) :
    angle (u t) (u x) ≤ ∫ y in t..x, ‖deriv u y‖ := by
  have hc := cos_le_inner_of_length hu hnorm ht htx hxL hπ
  have hΛ0 : 0 ≤ ∫ y in t..x, ‖deriv u y‖ :=
    intervalIntegral.integral_nonneg htx fun _ _ => norm_nonneg _
  have hut : ‖u t‖ = 1 := hnorm t ⟨ht, htx.trans hxL⟩
  have hux : ‖u x‖ = 1 := hnorm x ⟨ht.trans htx, hxL⟩
  have hinner : |⟪u t, u x⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (u t) (u x); rwa [hut, hux, one_mul] at this
  rw [angle, hut, hux, mul_one, div_one]
  calc arccos ⟪u t, u x⟫ ≤ arccos (cos (∫ y in t..x, ‖deriv u y‖)) :=
        strictAntiOn_arccos.antitoneOn ⟨neg_one_le_cos _, cos_le_one _⟩
          ⟨(abs_le.1 hinner).1, (abs_le.1 hinner).2⟩ hc
    _ = ∫ y in t..x, ‖deriv u y‖ := arccos_cos hΛ0 hπ

/-- **Schur's comparison theorem, total curvature form.** Let `σ` be a convex plane arc of
length `L` with tangent angle `θ`, and let `γ` be a unit-speed `C²` curve of length `L` in a real
inner product space. If on every subarc `[t, s]` the total curvature `∫ₜˢ ‖γ''‖` of `γ` is at
most the turning `θ s - θ t` of `σ`, then `‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖`. -/
theorem schur_of_totalCurvature {L : ℝ} (hL : 0 ≤ L) {σ : ℝ → ℂ} {θ : ℝ → ℝ}
    (hσ : ConvexArc L σ θ) {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ)
    (hγu : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1)
    (htc : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, t ≤ s →
      ∫ x in t..s, ‖deriv (deriv γ) x‖ ≤ θ s - θ t) :
    ‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖ := by
  have hγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.1 hγ).2.2
  refine schur hL hσ (hγ.of_le (by norm_num)) hγu fun t ht s hs hts hπ => ?_
  exact (angle_le_length hγ1 hγu ht.1 hts hs.2 ((htc t ht s hs hts).trans hπ)).trans
    (htc t ht s hs hts)

/-- **Schur's comparison theorem, curvature form.** Let `σ` be a convex plane arc of length `L`
with `C¹` tangent angle `θ`, so that its curvature is `θ'`, and let `γ` be a unit-speed `C²`
curve of length `L` in a real inner product space. If the curvature `‖γ''‖` of `γ` is at most
`θ'` on `[0, L]`, then `‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖`. -/
theorem schur_of_curvature {L : ℝ} (hL : 0 ≤ L) {σ : ℝ → ℂ} {θ : ℝ → ℝ}
    (hσ : ConvexArc L σ θ) (hθ : ContDiff ℝ 1 θ) {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ)
    (hγu : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ = 1)
    (hκ : ∀ x ∈ Icc 0 L, ‖deriv (deriv γ) x‖ ≤ deriv θ x) :
    ‖σ L - σ 0‖ ≤ ‖γ L - γ 0‖ := by
  have hγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.1 hγ).2.2
  have hθd : Differentiable ℝ θ := hθ.differentiable one_ne_zero
  refine schur_of_totalCurvature hL hσ hγ hγu fun t ht s hs hts => ?_
  calc ∫ x in t..s, ‖deriv (deriv γ) x‖ ≤ ∫ x in t..s, deriv θ x :=
        intervalIntegral.integral_mono_on hts
          ((hγ1.continuous_deriv le_rfl).norm.intervalIntegrable _ _)
          ((hθ.continuous_deriv le_rfl).intervalIntegrable _ _)
          fun x hx => hκ x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩
    _ = θ s - θ t := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hθd x).hasDerivAt) ((hθ.continuous_deriv le_rfl).intervalIntegrable _ _)

end OMA.Schur
