module
public import Strips.Profiles
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-! A polynomial number of tests costs a vanishing fraction of the available bits. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

open Filter

theorem poly_bound {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^4 ≤ (2:ℝ)^(c*n) := by
  let r := (2:ℝ)^c
  have hr : 1 < r := one_lt_rpow (by norm_num) hc
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4 hr).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hn
  change K*((n:ℝ)^4/r^n) ≤ 1 at hn
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (zero_lt_one.trans hr) _),one_mul] at hn
  rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_natCast]
  exact hn

theorem expense_linear (α : Type*) [Fintype α] (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    expense α l (2*n) ≤ n * expense α l 2 := by
  unfold expense
  rw [Nat.mul_left_comm n, ← Nat.mul_assoc n]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add, Nat.mul_one, show 2*n*Fintype.card α*2 =
    n*(2*Fintype.card α*2) by ring]
  omega

theorem choose_scale (α : Type*) [Fintype α] (l k : ℕ) {c : ℝ} (hc : 0 < c)
    (M₀ : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ M₀ ≤ (n:ℝ) ∧
      (((k*n*expense α l (2*n) : ℕ):ℝ)+1)^2 ≤ (2:ℝ)^(c*n) := by
  let K := k * expense α l 2 + 1
  obtain ⟨n,hn,hN,hp⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀).and
    (poly_bound hc ((K:ℝ)^2)))).exists
  have h1 : k*n*expense α l (2*n) + 1 ≤ K*n^2 := by
    have h := Nat.mul_le_mul_left (k*n) (expense_linear α l hn)
    have h' : (1:ℕ) ≤ n^2 := one_le_pow₀ hn
    unfold K
    rw [add_mul,one_mul,mul_right_comm k (expense α l 2) (n^2)]
    rw [show k*n*(n*expense α l 2) = k*n^2*expense α l 2 by ring] at h
    exact Nat.add_le_add h h'
  refine ⟨n,hn,hN, le_trans ?_ hp⟩
  have h2 := Nat.pow_le_pow_left h1 2
  rw [mul_pow,← pow_mul] at h2
  exact_mod_cast h2

end Mesh838.Corridor
