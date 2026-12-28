import Masks.Potential

/-! The sum of both chain budgets for the three rounds. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

variable {t : ℕ}

def H (i : PairId t) := size t - fstBit i
def W (i : PairId t) := size t - sndBit i
def T (i : Fin t) := size t - endBit i

lemma pos_le (i : PairId t) : pos i < 32*t := by unfold pos; split_ifs <;> omega

lemma twice (i : PairId t) : H i = 2*W i := by
  have hh := pos_le i
  unfold H W size fstBit sndBit early late bBits
  omega

def bill (t : ℕ) (b : Bool) :=
  (bound b + 2*Qg b)*(∑ i : PairId t, W i) + Qb b*(∑ i : Fin t, T i)

lemma split_cost (S : Finset (Cut t)) :
    ∑ d ∈ S, price d = (∑ i : PairId t,
      ((hits S (bodyAt i) + hits S (headAt i) * 2 + 2*hits S (fillAt i)) * W i)) +
      (∑ i : Fin t, hits S (tailAt i)*T i) := by
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    let _ : DecidablePred (fun d => d ∈ S) := fun d => Finset.decidableMem d S
    have hu : univ.filter (fun d => d ∈ S) = S := by ext x; simp
    have hu' := Finset.sum_filter (s := univ) (fun d => d ∈ S) price
    rw [hu] at hu'
    exact hu'
  rw [he,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  change (∑ i : PairId t, ∑ j : Fin span, if headAt i j ∈ S then H i else 0) +
      ((∑ i : PairId t, ∑ j : Fin gWidth, if fillAt i j ∈ S then H i else 0) +
      ((∑ i : PairId t, ∑ j : Fin span, if bodyAt i j ∈ S then W i else 0) +
      (∑ i : Fin t, ∑ j : Fin bWidth, if tailAt i j ∈ S then T i else 0))) = _
  simp only [sum_hits,twice]
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply congrArg (· + (∑ i : Fin t, hits S (tailAt i)*T i))
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  rw [split_cost,bill,mul_sum,mul_sum]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (pair_rise h i)
      (Nat.mul_le_mul_left 2 (fill_hits h i)))
  · exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (tail_hits h i))

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+size t)+bill t true+bill t false

lemma total_le (t : ℕ) : total t ≤ 2*(1+5*size t) +
    (span+2*gWidth)*(∑ i : PairId t, W i) + bWidth*(∑ i : Fin t, T i) := by
  have hp : bound true + bound false = span := rfl
  have hg : Qg true + Qg false = gWidth := Layer.quota_sum (Nat.div_le_self _ _)
  have hb : Qb true + Qb false = bWidth := Layer.quota_sum (Nat.div_le_self _ _)
  have hc := cut_card t
  calc
    _ ≤ 2*(1+5*size t)+bill t true+bill t false := by
      unfold total
      omega
    _ = _ := by
      rw [← hp, ← hg, ← hb]
      unfold bill
      ring

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(size t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Masks
