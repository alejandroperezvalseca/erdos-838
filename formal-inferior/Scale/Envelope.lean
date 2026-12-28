module
public import Scale.Polynomial
public import Scale.Equivalent

/-! The limiting weighted minimum, with a uniform finite-size estimate. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Asymptotics Real Filter Topology

theorem A_compare {t : ℝ} (ht : 0 ≤ t) {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    A t m ≤ exp (t/N) * A t N := by
  obtain ⟨P,hp,hn,hz⟩ := A_attained t N
  obtain ⟨Q,hq,hc,hle⟩ := extend hn (by omega) (by omega : P.card ≤ m+N)
    (by positivity : 0 ≤ t/N)
  rw [hp,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),hz] at hle
  exact (A_mono ht hm (Nat.le_add_right m N)).trans ((A_le hq hc t).trans hle)

def Phi (t : ℝ) : ℝ := ⨆ j : ℕ, A t (j+1)

theorem Phi_bdd {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun j : ℕ ↦ A t (j+1)) := by
  refine ⟨exp (t/(1:ℕ)) * A t 1,?_⟩
  rintro _ ⟨j,rfl⟩
  exact A_compare ht (Nat.succ_pos j) (by decide)

theorem Phi_error {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    A t N ≤ Phi t ∧ Phi t ≤ exp (t/N) * A t N := by
  constructor
  · have h := le_ciSup (Phi_bdd ht) (N-1)
    rwa [Nat.sub_add_cancel hN] at h
  · exact ciSup_le fun j ↦ A_compare ht (Nat.succ_pos j) hN

theorem tendsto_Phi {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ ↦ A t (j+1)) atTop (𝓝 (Phi t)) :=
  tendsto_atTop_ciSup (fun i _j h ↦ A_mono ht (Nat.succ_pos i) (Nat.succ_le_succ h)) (Phi_bdd ht)

theorem Phi_at_nat {n : ℕ} (hn : 0 < n) :
    (f n:ℝ) ≤ Phi n ∧ Phi n ≤ exp 1 * f n := by
  have h := Phi_error (t := n) (by positivity) hn
  rwa [A_diag hn, div_self (by positivity : (n:ℝ) ≠ 0)] at h

theorem Phi_log {n : ℕ} (hn : 0 < n) :
    0 ≤ log (Phi n) - log (f n) ∧ log (Phi n) - log (f n) ≤ 1 := by
  obtain ⟨hl,hu⟩ := Phi_at_nat hn
  have hp : (0:ℝ) < f n := by exact_mod_cast f_pos n
  have hh := log_le_log (hp.trans_le hl) hu
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hh
  exact ⟨sub_nonneg.mpr (log_le_log hp hl),by linarith⟩

theorem Phi_equivalent :
    (fun n : ℕ ↦ log (f n)) ~[atTop] (fun n ↦ log (Phi n)) := by
  apply Asymptotics.IsEquivalent.symm
  have hz : ∀ᶠ n : ℕ in atTop, log (f n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hl,hu⟩ := log_size hn
    exact (hl.trans_le hu).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hz).mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (ht.const_div_atTop 1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hl,hu⟩ := log_size hn
  have hp := hl.trans_le hu
  obtain ⟨ha,hb⟩ := Phi_log (n := n) (by omega)
  change ‖log (Phi n)/log (f n)-1‖ ≤ 1/log n
  rw [norm_eq_abs, div_sub_one hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg ha]
  exact (div_le_div_of_nonneg_right hb hp.le).trans (one_div_le_one_div_of_le hl hu)

end LowerHalf.Weighted
