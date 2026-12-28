import Masks.Messages

/-! Charge two units at each mask edge and one at each expansion edge. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Str (size t)} {b : Bool}

def base (i : PairId t) := stride * i.val
def tape (i : PairId t) (x : Str (size t)) := word (listIn x i) (placeIn x i)
def level (i : PairId t) (b : Bool) (x : Str (size t)) (k : ℕ) :=
  ((tape i x).take k).count b

lemma tape_len (i : PairId t) (x : Str (size t)) : (tape i x).length = span :=
  word_len _ _

lemma missing (h : (tree t).Walk b S U) (d : Cut t) (hd : d ∉ S) :
    U (angle d) = U (angle d+1) := by
  apply h.rest
  intro e he heq
  have hh : e = d := (tree t).priority heq
  exact hd (hh ▸ he)

lemma at_body (h : (tree t).Walk b S U) (i : PairId t) (j : Fin span) :
    level i b (U (base i + 2*j.val)) j.val + (if bodyAt i j ∈ S then 1 else 0) ≤
      level i b (U (base i + 2*j.val + 1)) (j.val+1) := by
  let x := U (base i + 2*j.val)
  let y := U (base i + 2*j.val + 1)
  have hy : j.val < (tape i y).length := by rw [tape_len]; exact j.isLt
  have hx : j.val < (tape i x).length := by rw [tape_len]; exact j.isLt
  change level i b x j.val + _ ≤ level i b y (j.val+1)
  unfold level
  rw [weight_next hy]
  split
  next hj =>
    have hc : (tree t).Cross b x y (bodyAt i j) := h.hit hj
    have hh : readAt (tape i y) j.val = b := hc.2.1
    have hp : (tape i x).take j.val = (tape i y).take j.val := by
      apply read_prefix hx.le hy.le
      intro k hk
      apply hc.2.2 (bodyAt i ⟨k,hk.trans j.isLt⟩)
      change stride * late i + 2*k < stride*late i + 2*j.val
      omega
    rw [hh,hp,ite_eq_left (by rfl : b = b)]
  next hj =>
    have hxy : x = y := missing h _ hj
    rw [hxy]
    exact Nat.le_add_right _ _

lemma at_head (h : (tree t).Walk b S U) (i : PairId t) (j : Fin span) :
    level i b (U (base i + 2*j.val + 1)) (j.val+1) +
        (if headAt i j ∈ S then 2 else 0) ≤
      level i b (U (base i + 2*(j.val+1))) (j.val+1) := by
  rw [show base i + 2*(j.val+1) = base i + (2*j.val+1) + 1 by omega,
    Nat.add_assoc (base i) (2*j.val) 1]
  split
  next hj =>
    have hc := h.hit hj
    apply advance b j hc.1 hc.2.1
    intro k hk
    apply hc.2.2 (headAt i k)
    change stride * early i + (2*k.val+1) < stride*early i + (2*j.val+1)
    omega
  next hj =>
    have hh : U (base i + (2*j.val+1)) = U (base i + (2*j.val+1)+1) := missing h _ hj
    rw [hh,Nat.add_zero]

lemma telescope {n : ℕ} (a : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ i : Fin n, g i.val + a i ≤ g (i.val+1)) :
    ∑ i, a i ≤ g n := by
  let v : ℕ → ℕ := fun i => if hi : i < n then a ⟨i,hi⟩ else 0
  have he : ∀ i : Fin n, a i = v i.val := by intro i; simp [v]
  rw [sum_congr rfl (fun i _ => he i), Fin.sum_univ_eq_sum_range v]
  have aux : ∀ m ≤ n, ∑ i ∈ range m, v i ≤ g m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h₀ := h ⟨m,hm⟩
      rw [show v m = a ⟨m,hm⟩ by simp [v,show m < n from hm]]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans h₀
  exact aux _ le_rfl

lemma sum_hits {n : ℕ} (S : Finset (Cut t)) (f : Fin n → Cut t) (p : ℕ) :
    ∑ j, (if f j ∈ S then p else 0) = hits S f * p := by
  let _ : DecidablePred (fun j => f j ∈ S) := fun j => Finset.decidableMem (f j) S
  refine (Finset.sum_filter (s := univ) (fun j => f j ∈ S) (fun _ => p)).symm.trans ?_
  rw [sum_const, smul_eq_mul]
  rfl

theorem pair_rise (h : (tree t).Walk b S U) (i : PairId t) :
    hits S (bodyAt i) + hits S (headAt i) * 2 ≤ bound b := by
  let g (k : ℕ) := level i b (U (base i + 2*k)) k
  let a (j : Fin span) :=
    (if bodyAt i j ∈ S then 1 else 0) + (if headAt i j ∈ S then 2 else 0)
  have hs : ∀ j : Fin span, g j.val + a j ≤ g (j.val+1) := by
    intro j
    unfold g a
    have h₁ := at_body h i j
    have h₂ := at_head h i j
    omega
  have hu := telescope a g hs
  unfold g a level at hu
  rw [sum_add_distrib, sum_hits S (bodyAt i) 1,sum_hits S (headAt i) 2,
    Nat.mul_one, List.take_of_length_le (tape_len _ _).le] at hu
  exact hu.trans_eq (word_count _ _ _)

def Qg (b : Bool) := Layer.quota gWidth (gWidth/2) b
def Qb (b : Bool) := Layer.quota bWidth (bWidth/2) b

lemma fill_hits (h : (tree t).Walk b S U) (i : PairId t) :
    hits S (fillAt i) ≤ Qg b := by
  let l := base i + 2*span
  have h₀ := h.interval (fillAt i) l (by
    intro j
    change base i + (2*span+j.val) = base i + 2*span+j.val
    omega) (by
    intro j k hjk
    change stride * early i + (2*span+j.val) < stride * early i + (2*span+k.val)
    omega)
  exact h₀.trans_eq (G.counts (fillIn (U (l+gWidth)) i) b)

lemma tail_hits (h : (tree t).Walk b S U) (i : Fin t) :
    hits S (tailAt i) ≤ Qb b := by
  let l := stride * (21*t+i.val)
  have h₀ := h.interval (tailAt i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (stride * last i))
  exact h₀.trans_eq (B.counts (tailIn (U (l+bWidth)) i) b)

end
end LowerHalf.Masks
