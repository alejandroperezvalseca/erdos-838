module
public import Strips.Gallery

@[expose] public section
/-! For a rectangular mesh the total, over all translations, of the information
in the projected corridor is monotone in each spacing. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {s t a b : ℕ}

theorem telescope (f : ℕ → ℝ) (hf : f 0 = 0) (A s : ℕ) :
    (∑ x ∈ range A, (f (x+1) - f (x+1-s))) = ∑ i ∈ range s, f (A-i) := by
  induction A with
  | zero => simp [hf]
  | succ A ih =>
    rw [sum_range_succ, ih]
    have h := sum_range_succ (fun i ↦ f (A+1-i)) s
    rw [sum_range_succ' (fun i ↦ f (A+1-i)) s] at h
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at h
    linarith

theorem axis_total (hs : 0 < s) (A : ℕ) :
    (∑ i ∈ range s, ((axis s (A-i)).card : ℝ)) = A := by
  rw [← telescope (fun x ↦ ((axis s x).card:ℝ)) (by simp)]
  have he : ∀ i : ℕ, ((axis s (i+1)).card : ℝ) - (axis s (i+1-s)).card = 1 := by
    intro i
    rw [axis_card hs (by omega)]
    push_cast
    ring
  simp [he]

namespace Region

variable (R : Region)
def price (A B s t : ℕ) : ℝ :=
  ∑ j ∈ range t, ∑ i ∈ range s, logb 2 ((R.gallery s (A-i) t (B-j)).card : ℝ)

theorem price_trans (hs : 0 < s) (ht : 0 < t) (A B : ℕ) :
    R.price A B s t = R.trans.price B A t s := by
  unfold price
  rw [sum_comm]
  simp only [R.card_trans hs ht]

theorem price_first (hs : 0 < s) (hs' : s ≤ a) (A B t : ℕ) :
    R.price A B s t ≤ R.price A B a t := by
  refine sum_le_sum ?_
  intro j hj
  let W := R.walls (axis t (B-j))
  simp only [R.card_gallery hs, R.card_gallery (hs.trans_le hs')]
  rw [← telescope (fun x ↦ logb 2 (W.count s x)) (by simp [Walls.count]),
    ← telescope (fun x ↦ logb 2 (W.count a x)) (by simp [Walls.count])]
  exact sum_le_sum (fun i _ ↦ W.increment hs hs' _)

theorem price_mono (hs : 0 < s) (hs' : s ≤ a) (ht : 0 < t) (ht' : t ≤ b) (A B : ℕ) :
    R.price A B s t ≤ R.price A B a b := by
  apply (R.price_first hs hs' A B t).trans
  rw [R.price_trans (hs.trans_le hs') ht,R.price_trans (hs.trans_le hs') (ht.trans_le ht')]
  exact R.trans.price_first ht ht' B A a

theorem price_nonneg (hs : 0 < s) (A B t : ℕ) : 0 ≤ R.price A B s t := by
  refine sum_nonneg (fun j _ ↦ sum_nonneg (fun i _ ↦ logb_nonneg (by norm_num) ?_))
  have h := R.gallery_pos hs (A-i) t (B-j)
  exact_mod_cast (show 1 ≤ (R.gallery s (A-i) t (B-j)).card from by exact_mod_cast h)

theorem price_bound (hs : 0 < s) (A B t : ℕ) :
    R.price A B s t ≤ (t:ℝ)*A + (s:ℝ)*B := by
  calc
    _ ≤ ∑ j ∈ range t, ∑ i ∈ range s,
        (((axis s (A-i)).card:ℝ) + (axis t (B-j)).card) := by
      refine sum_le_sum (fun j _ ↦ sum_le_sum (fun i _ ↦ ?_))
      have h := logb_le_logb_of_le (b := 2) (by norm_num) (R.gallery_pos hs (A-i) t (B-j))
        (R.gallery_bound hs (A-i) t (B-j))
      rw [logb_pow] at h
      simpa using h
    _ ≤ _ := by
      by_cases ht : 0 < t
      · simp only [sum_add_distrib, axis_total hs, sum_const, card_range, nsmul_eq_mul,
          ← mul_sum,axis_total ht]
        exact le_rfl
      · simp [Nat.eq_zero_of_not_pos ht]
        positivity
end Region
end Mesh838.Corridor
