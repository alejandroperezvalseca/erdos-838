import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite binomial lower bound, proved using the largest term. -/
namespace LowerHalf.Masks
open Finset

def term (a b m i : ℕ) :=
  ((a+b)*m).choose i * a^i * b^((a+b)*m-i)

lemma recurrence {a b m i : ℕ} (h : i < (a+b)*m) :
    term a b m (i+1) * ((i+1)*b) = term a b m i * (((a+b)*m-i)*a) := by
  let n := (a+b)*m
  have he : n-i = n-(i+1)+1 := by unfold n; omega
  unfold term
  change n.choose (i+1)*a^(i+1)*b^(n-(i+1))*((i+1)*b) =
    n.choose i*a^i*b^(n-i)*((n-i)*a)
  rw [pow_succ a, show b^(n-i) = b^(n-(i+1))*b by rw [he,pow_succ]]
  calc
    _ = n.choose (i+1)*(i+1) * (a^i*a*b^(n-(i+1))*b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma term_le (a b m : ℕ) (hb : 0 < b) (i : ℕ) (hi : i ≤ (a+b)*m) :
    term a b m i ≤ term a b m (a*m) := by
  have up : ∀ j ≤ a*m, ∀ k ≤ j, term a b m k ≤ term a b m j := by
    intro j hj
    induction j with
    | zero => intro k hk; rw [show k = 0 by omega]
    | succ j ih =>
      intro k hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · apply (ih (by omega) k (by omega)).trans
        apply Nat.le_of_mul_le_mul_right _ (show 0 < (j+1)*b by positivity)
        rw [recurrence (by rw [Nat.add_mul]; omega : j < (a+b)*m)]
        apply Nat.mul_le_mul_left
        calc
          _ ≤ a*m*b := Nat.mul_le_mul_right b hj
          _ = b*m*a := by ring
          _ ≤ _ := Nat.mul_le_mul_right a (by rw [Nat.add_mul]; omega)
      · exact le_rfl
  rcases le_total i (a*m) with hk | hk
  · exact up _ le_rfl _ hk
  induction i, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ i hik ih =>
    apply le_trans _ (ih (by omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*b by positivity)
    rw [recurrence (by omega : i < (a+b)*m)]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ b*m*a := Nat.mul_le_mul_right a (by rw [Nat.add_mul]; omega)
      _ = a*m*b := by ring
      _ ≤ _ := Nat.mul_le_mul_right b (by omega)

lemma peak (a b m : ℕ) (hb : 0 < b) :
    ((a+b)^(a+b))^m ≤ (((a+b)*m+1)*((a+b)*m).choose (a*m)) * (a^a*b^b)^m := by
  have h := sum_le_card_nsmul (range ((a+b)*m+1)) (term a b m)
    (term a b m (a*m)) (fun i hi => term_le a b m hb i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [card_range, Nat.nsmul_eq_mul] at h
  calc
    _ = ∑ i ∈ range ((a+b)*m+1), term a b m i := by
      rw [← pow_mul,add_pow]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_id]
      unfold term; ring
    _ ≤ _ := h
    _ = _ := by
      unfold term
      rw [show (a+b)*m-a*m = b*m by rw [Nat.add_mul]; omega,
        mul_pow, ← pow_mul, ← pow_mul]
      ring

set_option exponentiation.threshold 1024 in
theorem choose_cert (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 19 ≤ 16*c)
    (hsize : (a+b)*512 + 1 ≤ 2^19)
    (h : 2^c * (a^a*b^b)^32 ≤ ((a+b)^(a+b))^32) :
    2^(16*c-19) ≤ ((a+b)*512).choose (a*512) := by
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^19 by positivity)
    rw [← pow_add,Nat.add_sub_of_le hc]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (a^a*b^b)^512 by positivity)
    have h₀ := Nat.pow_le_pow_left h 16
    rw [mul_pow,← pow_mul, ← pow_mul, ← pow_mul,Nat.mul_comm c 16] at h₀
    exact h₀.trans ((peak a b 512 hb).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)))

end LowerHalf.Masks
