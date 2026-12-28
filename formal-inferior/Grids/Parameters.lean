import JSP694.RefDynamics

/-! A choice of the band width made before either of the two large scales. -/
namespace Mesh838
open JSP694.RefDynamics

theorem choose_width {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    ∃ b : ℝ, 16 ≤ b ∧ 1-2*δ < 1-δ-(4/b)*Real.logb 2 (2*b/δ+4) := by
  let b := 256/δ^3
  have hb : 16 ≤ b := by
    apply (le_div_iff₀ (pow_pos hd 3)).mpr
    have hc := pow_le_pow_left₀ hd.le (by linarith : δ ≤ 1) 3
    linarith
  have hb' : 0 < b := by linarith
  have he : b*δ^3 = 256 := div_mul_cancel₀ _ (pow_pos hd 3).ne'
  let x := 2*b/δ+4
  have hx : 1 ≤ x := by unfold x; linarith [show 0 < 2*b/δ by positivity]
  have hx' : x*δ = 2*b+4*δ := by unfold x; rw [add_mul, div_mul_cancel₀ _ hd.ne']
  have hu : (8 * Real.sqrt x)^2 < (b*δ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hb, hd', hx', congrArg (fun y : ℝ ↦ b*y) he]
  have hv : 8 * Real.sqrt x < b*δ := by
    by_contra! h
    exact (not_le_of_gt hu) (pow_le_pow_left₀ (mul_pos hb' hd).le h 2)
  have hw : (4/b)*Real.logb 2 x < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb']
    linarith only [logb2_le_two_sqrt hx, hv]
  exact ⟨b,hb,by dsimp only [x] at hw; linarith⟩

end Mesh838
