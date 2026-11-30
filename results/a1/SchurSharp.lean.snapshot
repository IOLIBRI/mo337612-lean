import Formal.SchurMO

/-!
# Schur's theorem fails without convexity

The comparison arc `σ = dir` on `[0, 3π]`, with tangent angle `θ s = s + π / 2`, satisfies the
first four conditions of `ConvexArc` but turns by `3π` and does not lie on one side of its chord.
The circle `γ` of radius `3 / 2`, which has curvature `2 / 3 ≤ 1`, satisfies the hypothesis of
`schur` with this `θ`, closes up at `3π`, and so has a shorter chord than `σ`. The conclusion of
`schur` therefore fails when the convexity conditions `turn_le` and `right_of_chord` are dropped.
-/

namespace OMA.Schur

open Real InnerProductGeometry RealInnerProductSpace Set

/-- The circle of radius `3 / 2` centred at the origin, parametrized by arclength. -/
noncomputable def bigCircle (s : ℝ) : ℂ := (3 / 2 : ℝ) • dir (2 * s / 3)

lemma hasDerivAt_bigCircle (s : ℝ) : HasDerivAt bigCircle (dir (2 * s / 3 + π / 2)) s := by
  have hl : HasDerivAt (fun x : ℝ => 2 * x / 3) (2 / 3) s := by
    simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).div_const 3
  have h := ((hasDerivAt_dir (2 * s / 3)).scomp s hl).const_smul (3 / 2 : ℝ)
  convert h using 1
  · funext x; simp [bigCircle]
  · rw [smul_smul]; norm_num

lemma dir_add_two_pi (a : ℝ) : dir (a + 2 * π) = dir a := by
  apply Complex.ext <;> simp [dir, cos_add_two_pi, sin_add_two_pi]

/-- **Schur's theorem needs convexity.** For `L = 3π`, `σ = dir` and `θ s = s + π / 2`, the
arc satisfies `contDiff`, `deriv_eq`, `continuousOn` and `monotoneOn` but not `turn_le` or
`right_of_chord`; the circle `bigCircle` satisfies every hypothesis of `schur`; and its chord is
shorter than the chord of `σ`. -/
theorem schur_fails_without_convexity :
    (ContDiff ℝ 1 dir ∧ (∀ s ∈ Icc 0 (3 * π), deriv dir s = dir (s + π / 2)) ∧
      ContinuousOn (fun s : ℝ => s + π / 2) (Icc 0 (3 * π)) ∧
      MonotoneOn (fun s : ℝ => s + π / 2) (Icc 0 (3 * π))) ∧
    ¬ ((3 * π + π / 2) - (0 + π / 2) ≤ 2 * π) ∧
    ¬ (∀ s ∈ Icc 0 (3 * π), (dir (3 * π) - dir 0).re * (dir s - dir 0).im -
        (dir (3 * π) - dir 0).im * (dir s - dir 0).re ≤ 0) ∧
    ContDiff ℝ 1 bigCircle ∧ (∀ s ∈ Icc 0 (3 * π), ‖deriv bigCircle s‖ = 1) ∧
    (∀ t ∈ Icc 0 (3 * π), ∀ s ∈ Icc 0 (3 * π), t ≤ s → (s + π / 2) - (t + π / 2) ≤ π →
      angle (deriv bigCircle t) (deriv bigCircle s) ≤ (s + π / 2) - (t + π / 2)) ∧
    ‖bigCircle (3 * π) - bigCircle 0‖ < ‖dir (3 * π) - dir 0‖ := by
  have hd : ∀ s, deriv bigCircle s = dir (2 * s / 3 + π / 2) :=
    fun s => (hasDerivAt_bigCircle s).deriv
  have h3 : dir (3 * π) = dir π := by
    rw [show 3 * π = π + 2 * π by ring, dir_add_two_pi]
  refine ⟨⟨contDiff_dir, fun s _ => (hasDerivAt_dir s).deriv,
    (continuous_id.add continuous_const).continuousOn,
    fun a _ b _ hab => show a + π / 2 ≤ b + π / 2 by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; linarith [pi_pos]
  · intro h
    have hs : 3 * π / 2 ∈ Icc 0 (3 * π) := ⟨by positivity, by linarith [pi_pos]⟩
    have := h _ hs
    rw [h3, show 3 * π / 2 = π / 2 + π by ring] at this
    simp [dir, cos_add_pi, sin_add_pi] at this
    linarith
  · unfold bigCircle
    exact (contDiff_dir.comp (by fun_prop : ContDiff ℝ 1 fun s : ℝ => 2 * s / 3)).const_smul _
  · intro s _; rw [hd, norm_dir]
  · intro t _ s _ hts _
    have hab : |(2 * t / 3 + π / 2) - (2 * s / 3 + π / 2)| ≤ π := by
      rw [abs_le]; constructor <;> nlinarith [pi_pos]
    rw [hd, hd, angle_dir hab, abs_of_nonpos (by linarith)]
    linarith
  · have hγ : bigCircle (3 * π) - bigCircle 0 = 0 := by
      unfold bigCircle
      rw [show 2 * (3 * π) / 3 = 0 + 2 * π by ring, dir_add_two_pi]; simp
    rw [hγ, norm_zero, h3]
    have : dir π - dir 0 = -2 := by apply Complex.ext <;> norm_num [dir]
    rw [this]; norm_num

end OMA.Schur
