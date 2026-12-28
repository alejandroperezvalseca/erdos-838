import Grids.Bridge
import Grids.Lower
import JSP694.Main

/-! Bounds on the common constant with the exact Formal Conjectures definition.
Existence and the comparison of f and g are from the JSP694 formalization. -/

open Filter JSP694.Main

noncomputable section
namespace Mesh838

theorem lower : (63:ℝ)/212 ≤ cBin := by
  by_contra! h
  let δ := (63/212-cBin)/100
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1/4 := by dsimp [δ]; linarith [one_eighth_le_cBin]
  have hev : ∀ᶠ n in atTop, gRate n < cBin+δ :=
    (tendsto_order.mp tendsto_aSeq).2 _ (by linarith)
  obtain ⟨n,hl,hr⟩ := ((eventually_lower hd hd').and hev).exists
  dsimp only [δ] at hl hr
  linarith

theorem convergence :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (Erdos838.f n : ℝ) / Real.logb 2 (n : ℝ)^2)
      atTop (nhds cBin) := by
  have h := tendsto_aSeq.sub Erdos838.log2_g_sub_log2_f_div_sq_tendsto_zero
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  unfold aSeq
  ring

theorem convergence_pair : Tendsto LowerHalf.ratio atTop (nhds cBin) := by
  apply convergence.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n from hn))
  simp only [same_minimum, LowerHalf.ratio, Real.logb]
  field_simp

theorem upper : cBin ≤ (2349:ℝ)/5000 :=
  LowerHalf.Four.coefficient convergence_pair

/-- This is the binary-logarithm normalization. -/
theorem bounds :
    ∃ c : ℝ, (63:ℝ)/212 ≤ c ∧ c ≤ (2349:ℝ)/5000 ∧
      Tendsto (fun n : ℕ ↦ Real.logb 2 (Erdos838.f n : ℝ) / Real.logb 2 (n : ℝ)^2)
        atTop (nhds c) := ⟨cBin,lower,upper,convergence⟩

/-- Direct normalization in the statements of Formal Conjectures. -/
theorem bounds_natlog :
    ∃ C : ℝ, (63:ℝ)/(212*Real.log 2) ≤ C ∧ C ≤ (2349:ℝ)/(5000*Real.log 2) ∧
      Tendsto (fun n : ℕ ↦ Real.log (Erdos838.f n : ℝ) / Real.log (n : ℝ)^2)
        atTop (nhds C) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨cBin/Real.log 2,?_,?_,tendsto_log_f_div_sq⟩
  · rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right lower h.le
  · rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right upper h.le

end Mesh838
