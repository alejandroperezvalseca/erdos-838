import Grids.Data
import Grids.Estimate

open scoped BigOperators EuclideanGeometry
open JSP694.RefProcess

/-! The finite inequality used at the end of the restriction argument. -/
namespace Mesh838

theorem finite_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) {M c δ : ℝ} (hd : 0 < δ)
    (hM : 5/δ ≤ M) (hL : 4/δ ≤ RD.L)
    (hQ : RD.Q₀ = 4) (hD : RD.totalBudget ≤
      (c+δ)*RD.L^2 + (RD.q:ℝ)*(δ*RD.L+4))
    (P : Finset ι) (B : Fin RD.q → Bool)
    (hS : ∑ r : Fin RD.q, (if B r = true then (1:ℝ) else 0) * (RD.aBud r + RD.cBud r) ≤
      (M/RD.L)*RD.totalBudget + δ*M*RD.L)
    (hP : (1 / 2) * (2:ℝ)^((1-2*δ-4*δ)*M) ≤ (P.card:ℝ))
    (hB : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → B (RD.band i j) = true)
    (hbu : Budget P RD.dCost (M/RD.L) (18*δ*M)) :
    (63:ℝ)/212 ≤ c+35*δ := by
  have hn : (2:ℝ)^((1-2*δ-4*δ)*M-1) ≤ (P.card:ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    linarith only [hP]
  have hq := RD.hq_le
  rw [hQ] at hq
  have hM' : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hL' := RD.hL_pos
  exact compare_losses hL' hM' hd hL hM hq hD hS
    (selected_bound RD P B hB hbu (by positivity) (by positivity) hn
      (show 0 < 63/106 * RD.L by positivity))

end Mesh838
