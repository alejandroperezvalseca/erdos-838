import Strips.Depth
import Strips.Arithmetic
import Strips.Scale
import Grids.Estimate

/-! The lower bound for the logarithmic product of the minimum chain counts. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real Erdos838
open scoped Classical EuclideanGeometry

open JSP694.RefProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) (B : Fin RD.q → Bool)

theorem log_size {δ : ℝ} {n N : ℕ} (hδ : δ ≤ 1/4)
    (hl : (1 / 2) * (2:ℝ)^((1-2*δ-4*δ)*n) ≤ (N:ℝ))
    (hu : (N:ℝ) ≤ (2:ℝ)^((1+4*δ)*n)) :
    0 < N ∧ (1-2*δ-4*δ)*n - 1 ≤ logb 2 (N:ℝ) ∧ N ≤ 2^(2*n) := by
  have hn : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hl
  refine ⟨Nat.cast_pos.mp hn,(le_logb_iff_rpow_le (by norm_num) hn).mpr ?_,?_⟩
  · rw [rpow_sub (by norm_num : (0:ℝ) < 2), rpow_one]
    linarith only [hl]
  · have hh := hu.trans (rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hδ] : 1+4*δ ≤ 2) (Nat.cast_nonneg n)))
    rw [show (2:ℝ)*n = ((2*n:ℕ):ℝ) by norm_num, rpow_natCast] at hh
    exact_mod_cast hh

def capTests (b n : ℕ) := expense (Palette b) (arity b) (2*n)

theorem bound_tests {m b n : ℕ} {δ : ℝ} (hm : 0 < m)
    (hD : outlay RD B /stepSize RD.L m ≤ 10*(m:ℝ)*n)
    (htests : (((10*m*RD.H*n*capTests b n:ℕ):ℝ)+1)^2 ≤ (2:ℝ)^(δ/m*n))
    (P : Finset ι) :
    Cells P (test RD.pos) (depth RD B (stepSize RD.L m) P * capTests b n) (δ/m*n) := by
  have h := (depth_bound RD B _ (stepSize_pos RD.hL_pos hm) P).trans
    (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  have hd : depth RD B (stepSize RD.L m) P ≤ 10*m*RD.H*n := by
    rw [mul_right_comm _ RD.H n]
    exact_mod_cast h
  refine line_cells RD.pos P (le_trans ?_ htests)
  have he := Nat.mul_le_mul_right (capTests b n) hd
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr he) _) _

theorem finite_strip_bound {δ c : ℝ} {m b n : ℕ} {P : Finset ι}
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hm : 0 < m) (hm' : 1 ≤ δ*m)
    (hn : 1 ≤ n) (hn' : 1 ≤ δ*n) (hb : 4*RD.b₀*m ≤ (b:ℝ))
    (htests : (((10*m*RD.H*n*capTests b n:ℕ):ℝ)+1)^2 ≤ (2:ℝ)^(δ/m*n))
    (hc : c ≤ 4) (hL : 4/δ ≤ RD.L) (hQ : RD.Q₀ = 4)
    (hD : RD.totalBudget ≤ (c+δ)*RD.L^2 + (RD.q:ℝ)*(δ*RD.L+4))
    (hS : outlay RD B ≤ ((n:ℝ)/RD.L)*RD.totalBudget + δ*(n:ℝ)*RD.L)
    (hl : (1 / 2) * (2:ℝ)^((1-2*δ-4*δ)*n) ≤ (P.card:ℝ))
    (hN : (P.card:ℝ) ≤ (2:ℝ)^((1+4*δ)*n))
    (hB : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → B (RD.band i j) = true)
    (hsp : Splittable RD P ((n:ℝ)/RD.L) (18*δ*n)) :
    (3:ℝ)/8 ≤ c+35*δ := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hq := RD.hq_le
  rw [hQ] at hq
  have hL0 := RD.hL_pos
  have hbudget := budget_loss hL0 hn0 hd hL hq hD hS
  have htest := bound_tests RD B hm (outlay_bound hL0 hn0 hd' hm hbudget hc) htests P
  let u := stepSize RD.L m
  have hu : 0 < u := stepSize_pos hL0 hm
  obtain ⟨hne,hlog,hnum⟩ := log_size hd' hl hN
  have hc' := side_choice hL0 hm hb
  have hr := fun s (hs : 0 < s) (_ : s ≤ m) ↦ split_rule RD B u hu hc' hnum hB hsp hs
  have hw := (board RD B u).multiscale (test RD.pos)
    (fun _ h ↦ depth_mono RD B u h) htest hr hm (card_pos.mp hne)
  exact normalized_loss hL0 hn0 hd hm hm' hn' hlog
    (hw.trans (mul_le_mul_of_nonneg_left (boards_bound RD B u hu) (Nat.cast_nonneg _))) hbudget

end Mesh838.Corridor
