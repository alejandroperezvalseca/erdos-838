import Four.Potential

/-! Summing the two bills. The reference length includes the discarded tail. -/
namespace LowerHalf.Four
open Finset
noncomputable section

variable {t : ℕ}

def W (i : Idx t) (s : Scale) := unit * (s.factor * volume i)

lemma head_price (i : Idx t) (s : Scale) (j : Fin s.span) :
    price (headAt i s j) = s.cost * W i s := by
  change virtual t - first i = _
  have hh := volume_le i
  cases s <;> simp only [first,virtual,unit,W,Scale.cost,Scale.q,Scale.factor] <;> omega

lemma body_price (i : Idx t) (s : Scale) (j : Fin s.span) :
    price (bodyAt i s j) = W i s := by
  change virtual t - later i s = _
  have hh := volume_le i
  cases s <;> simp only [later,virtual,unit,W,Scale.factor] <;> omega

def bill (t : ℕ) (b : Bool) :=
  ∑ i : Idx t, ∑ s : Scale, s.bound b * W i s

lemma block_cost (S : Finset (Cut t)) (i : Idx t) (s : Scale) :
    (∑ j : Fin s.span, ((if headAt i s j ∈ S then price (headAt i s j) else 0) +
       (if bodyAt i s j ∈ S then price (bodyAt i s j) else 0))) =
      (hits S (bodyAt i s) + hits S (headAt i s) * s.cost) * W i s := by
  simp only [head_price,body_price,sum_add_distrib,sum_hits]
  ring

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    let _ : DecidablePred (fun d => d ∈ S) := fun d => Finset.decidableMem d S
    have hu : univ.filter (fun d => d ∈ S) = S := by ext x; simp
    have hu' := Finset.sum_filter (s := univ) (fun d => d ∈ S) price
    rw [hu] at hu'
    exact hu'
  rw [he,bill,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro s _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  exact (block_cost S i s).le.trans (Nat.mul_le_mul_right _ (pair_rise h i s))

def factorSum := 5975*8*262144*unit

lemma scales (i : Idx t) :
    (∑ s : Scale, s.bound true * W i s) + (∑ s : Scale, s.bound false * W i s) =
      factorSum * volume i := by
  rw [← sum_add_distrib]
  simp only [← Nat.add_mul,Scale.bound_sum]
  have hall : (univ : Finset Scale) = {.one,.two,.four,.eight} := rfl
  rw [hall]
  simp [W,Scale.factor,Scale.span,Scale.q,Scale.copies,factorSum]
  ring

lemma both_bills (t : ℕ) :
    bill t true + bill t false = factorSum * ∑ i : Idx t, volume i := by
  unfold bill
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl (fun i _ => scales i)

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+size t)+bill t true+bill t false

lemma total_le (t : ℕ) :
    total t ≤ 2*(1+limit t+size t) + factorSum * (∑ i : Idx t, volume i) := by
  rw [total,Nat.add_assoc _ (bill t true),both_bills]
  have := cut_card t
  omega

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(size t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Four
