import Formal.Mo337612
import Formal.SchurCurvature

/-!
# MathOverflow 337612 as a case of Schur's comparison theorem

The unit circle `dir`, with tangent angle `s + π / 2`, is a convex arc on `[0, l]` for
`0 ≤ l ≤ 2π`, and the tangent of an admissible path turns by at most `s - t` between `t ≤ s`.
`schur` therefore gives the lower bound `2 sin (l / 2) ≤ ‖γ l - γ 0‖` of
`OMA.S_mo_337612.main` for every `l ∈ [0, 2π]`.

`admissible_of_norm_deriv_deriv_le_one` links the angle condition of the question to curvature: a
unit-speed `C²` plane path with `‖γ''‖ ≤ 1` on `[0, l]` is admissible.
-/

namespace OMA.Schur

open Real InnerProductGeometry RealInnerProductSpace Set

lemma dir_eq : dir = fun x : ℝ => (cos x : ℂ) + (sin x : ℂ) * Complex.I := by
  funext x
  apply Complex.ext <;>
    simp only [dir, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

lemma hasDerivAt_dir (a : ℝ) : HasDerivAt dir (dir (a + π / 2)) a := by
  have h := ((hasDerivAt_cos a).ofReal_comp).add
    ((hasDerivAt_sin a).ofReal_comp.mul_const Complex.I)
  have hfun : ((fun y : ℝ => (cos y : ℂ)) + fun y => (sin y : ℂ) * Complex.I) = dir := by
    rw [dir_eq]; rfl
  rw [hfun] at h
  convert h using 1
  apply Complex.ext <;>
    simp only [dir, cos_add_pi_div_two, sin_add_pi_div_two, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im] <;> ring

lemma contDiff_dir : ContDiff ℝ 1 dir := by
  rw [dir_eq]
  have hc : ContDiff ℝ 1 (fun x : ℝ => (cos x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_cos
  have hs : ContDiff ℝ 1 (fun x : ℝ => (sin x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_sin
  exact hc.add (hs.mul contDiff_const)

lemma cos_eq_half (x : ℝ) : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
  rw [← cos_two_mul]; ring_nf

lemma sin_eq_half (x : ℝ) : sin x = 2 * sin (x / 2) * cos (x / 2) := by
  rw [← sin_two_mul]; ring_nf

/-- An arc of the unit circle of length at most `2π` is convex together with its chord. -/
lemma convexArc_dir {l : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2 * π) :
    ConvexArc l dir (fun s => s + π / 2) where
  contDiff := contDiff_dir
  deriv_eq s _ := (hasDerivAt_dir s).deriv
  continuousOn := (continuous_id.add continuous_const).continuousOn
  monotoneOn := fun a _ b _ hab => show a + π / 2 ≤ b + π / 2 by linarith
  turn_le := show l + π / 2 - (0 + π / 2) ≤ 2 * π by linarith
  right_of_chord s hs := by
    obtain ⟨hs0, hsl⟩ := hs
    simp only [dir, Complex.sub_re, Complex.sub_im, cos_zero, sin_zero, sub_zero]
    have key : (cos l - 1) * sin s - sin l * (cos s - 1) =
        4 * sin (l / 2) * sin (s / 2) * sin (s / 2 - l / 2) := by
      rw [cos_eq_half l, sin_eq_half l, cos_eq_half s, sin_eq_half s, sin_sub]
      linear_combination (4 * sin (s / 2) * cos (s / 2)) * sin_sq_add_cos_sq (l / 2) -
        (4 * sin (l / 2) * cos (l / 2)) * sin_sq_add_cos_sq (s / 2)
    rw [key]
    have ha : 0 ≤ sin (l / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hb : 0 ≤ sin (s / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc : sin (s / 2 - l / 2) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num) ha) hb) hc

lemma norm_dir_sub_dir_zero {l : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2 * π) :
    ‖dir l - dir 0‖ = 2 * sin (l / 2) := by
  have hs : 0 ≤ sin (l / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [dir, Complex.sub_re, Complex.sub_im, cos_zero, sin_zero, sub_zero]
  rw [cos_eq_half l, sin_eq_half l]
  nlinarith [sin_sq_add_cos_sq (l / 2)]

/-- **MO 337612, lower bound, from Schur's theorem.** An admissible path of length
`l ∈ [0, 2π]` has endpoints at distance at least `2 sin (l / 2)`. -/
theorem lower_bound_of_schur {l : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2 * π)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : OMA.S_mo_337612.Admissible l γ) :
    2 * sin (l / 2) ≤ ‖γ l - γ 0‖ := by
  obtain ⟨hC, hunit, hang⟩ := hγ
  have h := schur hl (convexArc_dir hl hl2) hC hunit fun t ht s hs hts hπ => by
    have e : s + π / 2 - (t + π / 2) = s - t := by ring
    simp only [e] at hπ ⊢
    rcases hts.lt_or_eq with hlt | heq
    · rcases hπ.lt_or_eq with hlt' | heq'
      · exact hang t ht s hs hlt (by linarith)
      · rw [heq']; exact angle_le_pi _ _
    · subst heq
      rw [sub_self, angle_self (norm_ne_zero_iff.1 (by rw [hunit t ht]; norm_num))]
  rwa [norm_dir_sub_dir_zero hl hl2] at h

/-- **Curvature at most 1 implies the angle condition.** A unit-speed `C²` plane path with
`‖γ''‖ ≤ 1` on `[0, l]` is admissible in the sense of MathOverflow 337612. -/
theorem admissible_of_norm_deriv_deriv_le_one {l : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ 2 γ) (hγu : ∀ t ∈ Icc 0 l, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Icc 0 l, ‖deriv (deriv γ) t‖ ≤ 1) : OMA.S_mo_337612.Admissible l γ := by
  have hγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.1 hγ).2.2
  refine ⟨hγ.of_le (by norm_num), hγu, fun t ht s hs hts hst => ?_⟩
  have hint : ∫ x in t..s, ‖deriv (deriv γ) x‖ ≤ s - t := by
    calc ∫ x in t..s, ‖deriv (deriv γ) x‖ ≤ ∫ _ in t..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hts.le
            ((hγ1.continuous_deriv le_rfl).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx => hκ x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩
      _ = s - t := by simp
  exact (angle_le_length hγ1 hγu ht.1 hts.le hs.2 (by linarith)).trans hint

end OMA.Schur
