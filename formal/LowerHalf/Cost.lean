import LowerHalf.Input

/-! Local costs in one interval of angular priorities. -/
namespace LowerHalf
open Finset
noncomputable section

variable {α δ : Type} {c : Code α δ} {b : Bool} {I : Finset δ} {V : ℕ → α} {n : ℕ}

def hits [DecidableEq δ] (I : Finset δ) (f : Fin n → δ) : ℕ := #{j | f j ∈ I}

/-- In a consecutive interval of angular ranks, if the physical times also
increase, every crossed bit still has its new value at the end of the interval. -/
lemma Code.Walk.interval [DecidableEq δ] (h : c.Walk b I V)
    (f : Fin n → δ) (l : ℕ) (hr : ∀ j, c.rank (f j) = l + j.val)
    (ht : ∀ j k, j.val < k.val → c.time (f j) < c.time (f k)) :
    hits I f ≤ weight (fun j => c.bit (V (l+n)) (f j)) b := by
  apply Finset.card_le_card
  intro j hj
  have hh := h.hit (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have rj := hr j
  have he := h.constant (l:=c.rank (f j)+1) (r:=l+n) (by omega) (f j)
  apply Eq.trans _ hh.2.1
  apply Eq.symm
  apply he
  intro e _ hl hu
  let k : Fin n := ⟨c.rank e - l, by omega⟩
  have hk : f k = e := c.priority (by rw [hr]; unfold k; dsimp; omega)
  rw [← hk]
  exact ht _ _ (by unfold k; dsimp; omega)

/-- A physically earlier bit is constant throughout such an interval. -/
lemma Code.Walk.fixed (h : c.Walk b I V)
    (f : Fin n → δ) (l : ℕ) (d : δ) (hr : ∀ j, c.rank (f j) = l + j.val)
    (ht : ∀ j, c.time d < c.time (f j)) :
    c.bit (V l) d = c.bit (V (l+n)) d := by
  apply h.constant (by omega)
  intro e _ hl hu
  let k : Fin n := ⟨c.rank e - l, by omega⟩
  have hk : f k = e := c.priority (by rw [hr]; unfold k; dsimp; omega)
  rw [← hk]
  exact ht _

namespace Calendar
open scoped Classical

def q (b : Bool) := Layer.quota D (D/2) b

theorem q_add : q true + q false = D := Layer.quota_sum (Nat.div_le_self _ _)

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Bits (L t)}
    (h : (tree t).Walk b S U)
include h

theorem front_bound (i : Front t) : hits S (front i) ≤ q b := by
  let l := 201*M t + D*i.val
  have h₀ := h.interval (front i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (M t + D*i.val))
  exact h₀.trans_eq (mainLayer.counts (part (U (l+D)) (startF i) G) b)

theorem after_bound (i : After t) : hits S (after i) ≤ q b := by
  let l := 201*M t + D*F t + D*i.val
  have h₀ := h.interval (after i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk l)
  exact h₀.trans_eq (mainLayer.counts (part (U (l+D)) (startA i) G) b)

def leftTip (i : Mark t) := 201*i.val + 100
def rightTip (i : Mark t) := 201*i.val + 101 + 100

theorem late_bound (i : Mark t) (s : Bool) :
    hits S (late i s) ≤ Layer.limit s
      (get (U (if s then rightTip i else leftTip i)) i.val) b := by
  let l := 201*i.val + (if s then 101 else 0)
  have h₀ := h.interval (late i s) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (M t + D*F t + 200*i.val + (if s then 100 else 0)))
  have he : (if s then rightTip i else leftTip i) = l+100 := by
    cases s <;> simp [rightTip,leftTip,l]
  rw [he]
  exact h₀.trans_eq (Layer.special_count s (get (U (l+100)) i.val)
    (part (U (l+100)) (tiny i s) 94) b)

theorem gate_fixed (i : Mark t) :
    get (U (leftTip i + 1)) i.val = get (U (rightTip i)) i.val := by
  have he := h.fixed (late i true) (201*i.val + 101) (early i)
    (fun _ => rfl) (by
      intro j
      change i.val < M t + D*F t + 200*i.val + 100 + j.val
      omega)
  exact he

theorem late_both (i : Mark t) :
    hits S (late i false) + hits S (late i true) ≤
      if early i ∈ S then 82 else 100 := by
  have hl := late_bound h i false
  have hr := late_bound h i true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hl hr
  rw [← gate_fixed h i] at hr
  apply (Nat.add_le_add hl hr).trans
  split
  next hi =>
    have he := h.hit hi
    have hu : get (U (leftTip i)) i.val = !b := he.1
    have hv : get (U (leftTip i+1)) i.val = b := he.2.1
    rw [hu,hv,Layer.limit_step]
  next hi =>
    have he : U (leftTip i) = U (leftTip i+1) := h.rest _ (by
      intro e he hr
      have hh : e = early i := (tree t).priority hr
      exact hi (hh ▸ he))
    rw [he, Layer.limit_sum]

def H (i : Mark t) := L t - i.val
def W (i : Mark t) := L t - startL i

theorem pair_bound (i : Mark t) :
    (if early i ∈ S then H i else 0) +
      (hits S (late i false) + hits S (late i true)) * W i ≤ 100 * W i := by
  have hs : H i ≤ 18*W i := by unfold H W L startL; omega
  have h₁ := Nat.mul_le_mul_right (W i) (late_both h i)
  split_ifs at * <;> omega

end Calendar
end
end LowerHalf
