import Masks.Alphabet
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Three rounds with 16t, 4t, t paired blocks, then t ordinary blocks. -/
namespace LowerHalf.Masks
open Finset

def gBits : ℕ := 287169
def gWidth : ℕ := gBits + 32
def bWidth : ℕ := bBits + 32
def stride : ℕ := 7000000
def size (t : ℕ) := 64*t*bBits

abbrev PairId (t : ℕ) := Fin (21*t)
abbrev Cut (t : ℕ) := (PairId t × Fin span) ⊕ (PairId t × Fin gWidth) ⊕
  (PairId t × Fin span) ⊕ (Fin t × Fin bWidth)
variable {t : ℕ}
def headAt (i : PairId t) (j : Fin span) : Cut t := .inl (i,j)
def fillAt (i : PairId t) (j : Fin gWidth) : Cut t := .inr (.inl (i,j))
def bodyAt (i : PairId t) (j : Fin span) : Cut t := .inr (.inr (.inl (i,j)))
def tailAt (i : Fin t) (j : Fin bWidth) : Cut t := .inr (.inr (.inr (i,j)))

def pos (i : PairId t) :=
  if i.val < 16*t then i.val else if i.val < 20*t then i.val+8*t else i.val+10*t

def early (i : PairId t) := 2*pos i
def late (i : PairId t) := 32*t + pos i
def last (i : Fin t) := 63*t + i.val

def start : Cut t → ℕ
  | .inl (i,_) => early i
  | .inr (.inl (i,_)) => early i
  | .inr (.inr (.inl (i,_))) => late i
  | .inr (.inr (.inr (i,_))) => last i

def subrank : Cut t → ℕ
  | .inl (_,j) => 2*j.val+1
  | .inr (.inl (_,j)) => 2*span+j.val
  | .inr (.inr (.inl (_,j))) => 2*j.val
  | .inr (.inr (.inr (_,j))) => j.val

def owner : Cut t → ℕ
  | .inl (i,_) => i.val
  | .inr (.inl (i,_)) => i.val
  | .inr (.inr (.inl (i,_))) => i.val
  | .inr (.inr (.inr (i,_))) => 21*t+i.val

def clock (d : Cut t) := stride * start d + subrank d
def angle (d : Cut t) := stride * owner d + subrank d
def off (d : Cut t) := start d * bBits
def price (d : Cut t) := size t - off d

lemma small (d : Cut t) : subrank d < stride := by
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    (have hj := j.isLt) <;>
    simp only [subrank,stride,span,gWidth,bWidth,gBits,bBits] at hj ⊢ <;> omega

lemma earlier {d e : Cut t} (h : off d < off e) : clock d < clock e := by
  have hd := small d
  unfold clock stride
  unfold off bBits at h
  unfold stride at hd
  omega

lemma first_pair (i : PairId t) : early i + 2 ≤ late i := by
  unfold early late pos
  split_ifs <;> omega

lemma pos_inj (i k : PairId t) (h : pos i = pos k) : i = k := by
  apply Fin.ext
  unfold pos at h
  split_ifs at h <;> omega

lemma angle_inj : Function.Injective (@angle t) := by
  intro d e h
  have hs := small d
  have ht := small e
  unfold angle stride at h
  unfold stride at hs ht
  have h₁ : owner d = owner e := by omega
  have h₂ : subrank d = subrank e := by omega
  clear h hs ht
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    rcases e with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ <;>
    simp only [owner,subrank,span] at h₁ h₂ <;>
    (try simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]) <;> omega

lemma clock_inj : Function.Injective (@clock t) := by
  intro d e h
  have hs := small d
  have ht := small e
  unfold clock stride at h
  unfold stride at hs ht
  have h₁ : start d = start e := by omega
  have h₂ : subrank d = subrank e := by omega
  apply angle_inj
  unfold angle
  rw [h₂]
  suffices hh : owner d = owner e by rw [hh]
  clear h hs ht
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    rcases e with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ <;>
    simp only [start,early,late,last,subrank,span] at h₁ h₂ <;>
    simp only [owner] <;>
    first | omega | exact congrArg Fin.val (pos_inj i k (by omega)) |
      (unfold pos at h₁; split_ifs at h₁ <;> omega)

lemma cut_card (t : ℕ) : Fintype.card (Cut t) ≤ 4*size t := by
  unfold Cut
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  unfold PairId
  repeat' rw [Fintype.card_prod]
  repeat' rw [Fintype.card_fin]
  unfold size gWidth bWidth span gBits bBits
  omega

lemma interval_cover (l : ℕ) (hl : l < 64*t) :
    (∃ i : PairId t, early i ≤ l ∧ l < early i + 2) ∨
    (∃ i : PairId t, l = late i) ∨ (∃ i : Fin t, l = last i) := by
  by_cases h₁ : l < 32*t
  · left
    refine ⟨⟨l/2, by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₂ : l < 48*t
  · right; left
    refine ⟨⟨l-32*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  by_cases h₃ : l < 56*t
  · left
    refine ⟨⟨l/2-8*t,by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₄ : l < 60*t
  · right; left
    refine ⟨⟨l-40*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  by_cases h₅ : l < 62*t
  · left
    refine ⟨⟨l/2-10*t,by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₆ : l < 63*t
  · right; left
    refine ⟨⟨l-42*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  · right; right
    refine ⟨⟨l-63*t,by omega⟩, ?_⟩
    unfold last; dsimp only; omega

end LowerHalf.Masks
