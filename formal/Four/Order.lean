import Four.Timing
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! The two orders on the same set of bit positions. -/
namespace LowerHalf.Four

abbrev Cut (t : ℕ) := Idx t × (Σ s : Scale, Fin s.span × Bool)
variable {t : ℕ}

def headAt (i : Idx t) (s : Scale) (j : Fin s.span) : Cut t := (i,⟨s,j,true⟩)
def bodyAt (i : Idx t) (s : Scale) (j : Fin s.span) : Cut t := (i,⟨s,j,false⟩)

def slot : Scale → ℕ
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3
def base (i : Idx t) (s : Scale) := 3000000000*(4*i.val+slot s)
def angle (d : Cut t) :=
  base d.1 d.2.1 + 2*d.2.2.1.val + (if d.2.2.2 then 1 else 0)
def off (d : Cut t) := if d.2.2.2 then first d.1 else later d.1 d.2.1
def price (d : Cut t) := virtual t - off d
def limit (t : ℕ) := 405900000000000*t
def clock (d : Cut t) := off d * limit t + angle d

lemma slot_lt (s : Scale) : slot s < 4 := by cases s <;> decide
lemma slot_eq {s s' : Scale} (h : slot s = slot s') : s = s' := by
  cases s <;> cases s' <;> simp [slot] at *
lemma span_lt (s : Scale) : s.span < 1500000000 := by cases s <;> decide

lemma angle_lt (d : Cut t) : angle d < limit t := by
  rcases d with ⟨i,s,j,b⟩
  have hj := j.isLt.trans (span_lt s)
  have hh := slot_lt s
  change base i s+2*j.val+(if b then 1 else 0) < limit t
  unfold base limit; split <;> omega

lemma angle_inj : Function.Injective (@angle t) := by
  rintro ⟨i,s,j,b⟩ ⟨k,s',l,c⟩ h
  change base i s+2*j.val+(if b then 1 else 0) =
    base k s'+2*l.val+(if c then 1 else 0) at h
  have hj := j.isLt.trans (span_lt s)
  have hl := l.isLt.trans (span_lt s')
  have hs := slot_lt s
  have ht := slot_lt s'
  unfold base at h
  have hi : i = k := Fin.ext (by split_ifs at h <;> omega)
  have he : s = s' := slot_eq (by split_ifs at h <;> omega)
  subst k s'
  have hu : j = l := Fin.ext (by split_ifs at h <;> omega)
  subst l
  have hb : b = c := by cases b <;> cases c <;> simp at h ⊢
  subst c
  rfl

lemma earlier {d e : Cut t} (h : off d < off e) : clock d < clock e := by
  unfold clock
  calc
    _ < off d*limit t+limit t := Nat.add_lt_add_left (angle_lt d) _
    _ = (off d+1)*limit t := (Nat.succ_mul _ _).symm
    _ ≤ off e*limit t := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

lemma clock_inj : Function.Injective (@clock t) := by
  intro d e h
  rcases lt_trichotomy (off d) (off e) with hh | hh | hh
  · exact absurd h (earlier hh).ne
  · unfold clock at h
    rw [hh] at h
    exact angle_inj (Nat.add_left_cancel h)
  · exact absurd h.symm (earlier hh).ne

lemma cut_card (t : ℕ) : Fintype.card (Cut t) ≤ limit t := by
  let f (d : Cut t) : Fin (limit t) := ⟨angle d,angle_lt d⟩
  have hf : Function.Injective f :=
    fun d e he => angle_inj (congrArg Fin.val he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

end LowerHalf.Four
