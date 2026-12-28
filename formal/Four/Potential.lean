import Four.Messages

/-! A charge of 2q for a header crossing and one for a text crossing. -/
namespace LowerHalf.Four
open Finset
open LowerHalf.Masks (Str readAt weight_next read_prefix)
noncomputable section

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Str (size t)} {b : Bool}

def level (i : Idx t) (s : Scale) (b : Bool) (x : Str (size t)) (k : ℕ) :=
  ((tape i s x).take k).count b

lemma tape_len (i : Idx t) (s : Scale) (x : Str (size t)) : (tape i s x).length = s.span :=
  s.word_len _ _

lemma missing (h : (tree t).Walk b S U) (d : Cut t) (hd : d ∉ S) :
    U (angle d) = U (angle d+1) := by
  apply h.rest
  intro e he heq
  have hh : e = d := (tree t).priority heq
  exact hd (hh ▸ he)

lemma at_body (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) (j : Fin s.span) :
    level i s b (U (base i s + 2*j.val)) j.val + (if bodyAt i s j ∈ S then 1 else 0) ≤
      level i s b (U (base i s + 2*j.val + 1)) (j.val+1) := by
  let x := U (base i s + 2*j.val)
  let y := U (base i s + 2*j.val + 1)
  have hy : j.val < (tape i s y).length := by rw [tape_len]; exact j.isLt
  have hx : j.val < (tape i s x).length := by rw [tape_len]; exact j.isLt
  change level i s b x j.val + _ ≤ level i s b y (j.val+1)
  unfold level
  rw [weight_next hy]
  split
  next hj =>
    have hc : (tree t).Cross b x y (bodyAt i s j) := h.hit hj
    have hh : readAt (tape i s y) j.val = b := hc.2.1
    have hp : (tape i s x).take j.val = (tape i s y).take j.val := by
      apply read_prefix hx.le hy.le
      intro k hk
      apply hc.2.2 (bodyAt i s ⟨k,hk.trans j.isLt⟩)
      change later i s * limit t + (base i s + 2*k) <
        later i s * limit t + (base i s + 2*j.val)
      omega
    rw [hh,hp,ite_eq_left (by rfl : b = b)]
  next hj =>
    have hxy : x = y := missing h _ hj
    rw [hxy]
    exact Nat.le_add_right _ _

lemma at_head (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) (j : Fin s.span) :
    level i s b (U (base i s + 2*j.val + 1)) (j.val+1) +
        (if headAt i s j ∈ S then s.cost else 0) ≤
      level i s b (U (base i s + 2*(j.val+1))) (j.val+1) := by
  rw [show base i s + 2*(j.val+1) = base i s + 2*j.val + 1 + 1 by omega]
  split
  next hj =>
    have hc := h.hit hj
    apply s.advance b j hc.1 hc.2.1
    intro k hk
    apply hc.2.2 (headAt i s k)
    change first i * limit t + (base i s + 2*k.val+1) <
      first i * limit t + (base i s + 2*j.val+1)
    omega
  next hj =>
    have hh : U (base i s + 2*j.val+1) = U (base i s + 2*j.val+1+1) := missing h _ hj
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

theorem pair_rise (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) :
    hits S (bodyAt i s) + hits S (headAt i s) * s.cost ≤ s.bound b := by
  let g (k : ℕ) := level i s b (U (base i s + 2*k)) k
  let a (j : Fin s.span) :=
    (if bodyAt i s j ∈ S then 1 else 0) + (if headAt i s j ∈ S then s.cost else 0)
  have hs : ∀ j : Fin s.span, g j.val + a j ≤ g (j.val+1) := by
    intro j
    unfold g a
    have h₁ := at_body h i s j
    have h₂ := at_head h i s j
    omega
  have hu := telescope a g hs
  unfold g a level at hu
  rw [sum_add_distrib, sum_hits S (bodyAt i s) 1,sum_hits S (headAt i s) s.cost,
    Nat.mul_one, List.take_of_length_le (tape_len _ _ _).le] at hu
  exact hu.trans_eq (s.word_count _ _ _)

end
end LowerHalf.Four
