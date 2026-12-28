module
public import Scale.Minimum

/-! An explicit cutoff and its logarithmic size. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Real Filter

/-- This cutoff depends only on the bit length of n. -/
def cutoff (n : ℕ) := (Nat.log 2 n + 1)^2

lemma size_le (n : ℕ) : n ≤ f n := by
  obtain ⟨P,hP,_,hc⟩ := minimum_attained n
  have he : P.image (fun p ↦ ({p} : Finset Point)) ⊆ polygons P := by
    intro S hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),?_⟩
    rw [coe_singleton]
    intro q hq
    have e : q = p := hq
    subst q
    simp
  have h := card_le_card he
  rw [card_image_of_injective _ (fun x y h ↦ singleton_inj.mp h),hc,hP] at h
  exact h

lemma log_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * log 2 ≤ log n ∧
    log n ≤ ((Nat.log 2 n : ℝ) + 1) * log 2 := by
  have hl : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hu : (n:ℝ) < 2^(Nat.log 2 n+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h1 := log_le_log (by positivity) hl
  have h2 := log_le_log (by positivity) hu.le
  rw [log_pow] at h1
  rw [log_pow,Nat.cast_add,Nat.cast_one] at h2
  exact ⟨h1,h2⟩

theorem cutoff_large : ∀ᶠ n in atTop, f n ≤ 2^cutoff n := by
  filter_upwards [Four.upper,eventually_ge_atTop 2] with n hn h2
  have hf : 0 < (f n:ℝ) := by exact_mod_cast f_pos n
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb : 0 < log 2 := log_pos (by norm_num)
  have he := (log_bounds (n := n) (by omega)).2
  have hp := pow_le_pow_left₀ hl.le he 2
  have ht := hn.trans (by norm_num : (2349:ℝ)/5000 ≤ 1)
  rw [ratio,div_le_iff₀ (by positivity),one_mul] at ht
  have hh : log (f n) ≤ log ((2:ℝ)^cutoff n) := by
    rw [log_pow,cutoff]
    push_cast
    apply le_of_mul_le_mul_right _ hb
    exact (ht.trans hp).trans_eq (by ring)
  exact_mod_cast (log_le_log_iff hf (by positivity)).mp hh

def C₀ : ℝ := 1 + log (5 / (log 2)^2)

lemma log_cutoff {n : ℕ} (h : 2 ≤ n) :
    1 + log ((cutoff n : ℝ)+1) ≤ C₀ + 2 * log (log n) := by
  have hb : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast h)
  have hp := hb.trans_le hl
  have hu : (Nat.log 2 n : ℝ) ≤ log n / log 2 :=
    (le_div_iff₀ hb).mpr (log_bounds (n := n) (by omega)).1
  have ha : 1 ≤ log n / log 2 := (le_div_iff₀ hb).mpr (by simpa)
  have hh : ((cutoff n : ℝ)+1) ≤ 5 / (log 2)^2 * (log n)^2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.log 2 n:ℝ)+1)
      (by linarith : (Nat.log 2 n:ℝ) + 1 ≤ 2*(log n/log 2)) 2
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha 2
    rw [cutoff]
    push_cast
    rw [show 5 / (log 2)^2 * (log n)^2 = 5 * (log n/log 2)^2 by ring]
    nlinarith
  have h3 := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_pow] at h3
  rw [C₀]
  push_cast at h3
  linarith

theorem finite_error {n N K : ℕ} (hn : 0 < n) (hN : n ≤ N)
    (hk : f n ≤ 2^K) :
    -log ((K:ℝ)+1) ≤ log (M n N K) - log (f n) ∧ log (M n N K) - log (f n) ≤ 1 := by
  obtain ⟨hl,hu⟩ := M_bounds hn hN hk
  have hf : 0 < (f n:ℝ) := by exact_mod_cast f_pos n
  have hm : 0 < M n N K := by
    by_contra! h
    exact (hf.trans_le hl).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  have h₁ := log_le_log hf hl
  have h₂ := log_le_log hm hu
  rw [log_mul (by positivity) hm.ne'] at h₁
  rw [log_mul (by positivity) hf.ne',log_exp] at h₂
  constructor <;> linarith

end LowerHalf.Weighted
