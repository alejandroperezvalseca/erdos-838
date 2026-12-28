import LowerHalf.Cost

/-! Adding up the block costs. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section
open scoped Classical

variable {t : ℕ}

def HF (i : Front t) := L t - startF i
def HA (i : After t) := L t - startA i

def bill (t : ℕ) (b : Bool) :=
  100 * (∑ i : Mark t, W i) + q b * ((∑ i : Front t, HF i) + (∑ i : After t, HA i))

lemma charge {n : ℕ} (S : Finset (Cut t)) (f : Fin n → Cut t) (u : ℕ) :
    (∑ j, if f j ∈ S then u else 0) = hits S f * u := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

lemma split_cost (S : Finset (Cut t)) :
    ∑ d ∈ S, price d =
      (∑ i : Mark t, ((if early i ∈ S then H i else 0) +
        (hits S (late i false) + hits S (late i true)) * W i)) +
      (∑ i : Front t, hits S (front i) * HF i) +
      (∑ i : After t, hits S (after i) * HA i) := by
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    rw [← sum_filter]
    congr 1
    ext x; simp
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i : Mark t, if early i ∈ S then H i else 0) +
    ((∑ i : Front t, ∑ j : Fin D, if front i j ∈ S then HF i else 0) +
    ((∑ i : Mark t, ((∑ j : Fin 100, if late i true j ∈ S then W i else 0) +
      (∑ j : Fin 100, if late i false j ∈ S then W i else 0))) +
    (∑ i : After t, ∑ j : Fin D, if after i j ∈ S then HA i else 0))) = _
  simp only [charge, Nat.add_mul, sum_add_distrib]
  omega

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  rw [split_cost, bill, Nat.mul_add, ← Nat.add_assoc, mul_sum, mul_sum, mul_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (sum_le_sum (fun i _ => pair_bound h i))
    (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (front_bound h i))))
    (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (after_bound h i)))

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+L t)+bill t true+bill t false

theorem total_le (t : ℕ) : total t ≤ 2*(1+3*L t) +
    200 * (∑ i : Mark t, W i) + D * ((∑ i : Front t, HF i) + (∑ i : After t, HA i)) := by
  rw [← q_add, Nat.add_mul]
  unfold total bill
  have h := cut_card t
  omega

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(L t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Calendar
