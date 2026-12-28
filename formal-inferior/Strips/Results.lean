import Grids.Bounds
import Strips.Limit

/-! Binary and natural logarithms for the very same minimum. -/

open Filter JSP694.Main

noncomputable section
namespace Mesh838.Corridor

theorem three_eighths : (3:ℝ)/8 ≤ cBin := by
  by_contra! h
  let δ := (3/8-cBin)/100
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1/4 := by dsimp [δ]; linarith [one_eighth_le_cBin]
  have hev : ∀ᶠ n in atTop, gRate n < cBin+δ :=
    (tendsto_order.mp tendsto_aSeq).2 _ (by linarith)
  obtain ⟨n,hl,hr⟩ := ((eventually_three_eighths hd hd').and hev).exists
  dsimp only [δ] at hl hr
  linarith

/-- This is the binary-logarithm normalization. -/
theorem bounds :
    ∃ c : ℝ, (3:ℝ)/8 ≤ c ∧ c ≤ (2349:ℝ)/5000 ∧
      Tendsto (fun n : ℕ ↦ Real.logb 2 (Erdos838.f n : ℝ) / Real.logb 2 (n : ℝ)^2)
        atTop (nhds c) := ⟨cBin,three_eighths,upper,convergence⟩

/-- Direct normalization in the statements of Formal Conjectures. -/
theorem bounds_natlog :
    ∃ C : ℝ, (3:ℝ)/(8*Real.log 2) ≤ C ∧ C ≤ (2349:ℝ)/(5000*Real.log 2) ∧
      Tendsto (fun n : ℕ ↦ Real.log (Erdos838.f n : ℝ) / Real.log (n : ℝ)^2)
        atTop (nhds C) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨cBin/Real.log 2,?_,?_,tendsto_log_f_div_sq⟩
  · rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right three_eighths h.le
  · rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right upper h.le

end Mesh838.Corridor
