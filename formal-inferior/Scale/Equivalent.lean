module
public import Scale.Cutoff
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! An equivalent of the logarithm with no unknown coefficient on the right. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Asymptotics Real Filter Topology

lemma log_size {n : ℕ} (h : 2 ≤ n) : 0 < log n ∧ log n ≤ log (f n) := by
  constructor
  · exact log_pos (by exact_mod_cast (show 1 < n by omega))
  · exact log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast size_le n)

lemma normalized_error {n N : ℕ} (h : 2 ≤ n) (hN : n ≤ N)
    (hk : f n ≤ 2^cutoff n) :
    |log (M n N (cutoff n)) / log (f n) - 1| ≤
      C₀ / log n + 2 * (log (log n) / log n) := by
  obtain ⟨hl,hu⟩ := finite_error (by omega : 0 < n) hN hk
  obtain ⟨ha,hb⟩ := log_size h
  have hc := ha.trans_le hb
  have he := log_cutoff h
  have hpos : 0 ≤ log ((cutoff n:ℝ)+1) := log_nonneg (by simp)
  have he' : |log (M n N (cutoff n)) - log (f n)| ≤ C₀ + 2 * log (log n) :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_div_assoc, ← add_div, div_sub_one hc.ne', abs_div, abs_of_pos hc]
  exact (div_le_div_of_nonneg_right he' hc.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans he') ha hb)

lemma error_vanishes :
    Tendsto (fun n : ℕ ↦ C₀ / log n + 2 * (log (log n) / log n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := ht.const_div_atTop C₀
  have h₂ : Tendsto (fun n : ℕ ↦ log (log n) / log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  simpa only [mul_zero,add_zero] using h₁.add (h₂.const_mul 2)

/-- A finite expression for each n, with an arbitrary ambient size. -/
theorem equivalent (N : ℕ → ℕ) (hN : ∀ᶠ n in atTop, n ≤ N n) :
    (fun n : ℕ ↦ log (f n)) ~[atTop] (fun n ↦ log (M n (N n) (cutoff n))) := by
  apply IsEquivalent.symm
  have hz : ∀ᶠ n : ℕ in atTop, log (f n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hl,hu⟩ := log_size hn
    exact (hl.trans_le hu).ne'
  apply (isEquivalent_iff_tendsto_one hz).mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ error_vanishes
  filter_upwards [eventually_ge_atTop 2,hN,cutoff_large] with n hn h hc
  rw [Real.norm_eq_abs]
  exact normalized_error hn h hc

/-- This choice uses samples of size n². No unknown limiting constant enters. -/
def estimate (n : ℕ) : ℝ := log (M n (n^2) (cutoff n))

theorem log_f_equivalent : (fun n : ℕ ↦ log (f n)) ~[atTop] estimate := by
  apply equivalent (fun n ↦ n^2)
  exact Eventually.of_forall fun n ↦ by
    rw [sq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.le_mul_of_pos_right _ hn

end LowerHalf.Weighted
