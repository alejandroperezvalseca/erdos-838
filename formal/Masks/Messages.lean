import Masks.Timing
import LowerHalf.Cost

/-! The physical bits recover every earlier input symbol. -/
namespace LowerHalf.Masks
open Finset
open LowerHalf.Calendar (part)
noncomputable section

def G : Layer gBits gWidth (gWidth/2) := Classical.choice (Layer.ordinary gBits (by decide))
def B : Layer bBits bWidth (bWidth/2) := Classical.choice (Layer.ordinary bBits (by decide))

variable {t : ℕ}

def fstBit (i : PairId t) := early i * bBits
def sndBit (i : PairId t) := late i * bBits
def endBit (i : Fin t) := last i * bBits

def listIn (x : Str (size t)) (i : PairId t) := part x (fstBit i) aBits
def fillIn (x : Str (size t)) (i : PairId t) := part x (fstBit i + aBits) gBits
def placeIn (x : Str (size t)) (i : PairId t) := part x (sndBit i) bBits
def tailIn (x : Str (size t)) (i : Fin t) := part x (endBit i) bBits

def bit (x : Str (size t)) : Cut t → Bool
  | .inl (i,j) => readAt (marks (listIn x i)) j
  | .inr (.inl (i,j)) => G.word (fillIn x i) j
  | .inr (.inr (.inl (i,j))) => readAt (word (listIn x i) (placeIn x i)) j
  | .inr (.inr (.inr (i,j))) => B.word (tailIn x i) j

lemma prior (i : PairId t) : fstBit i < sndBit i := by
  have hh := first_pair i
  unfold fstBit sndBit bBits; omega

lemma locate (k : ℕ) (hk : k < size t) :
    (∃ i : PairId t, ∃ j : Fin aBits, k = fstBit i + j.val) ∨
    (∃ i : PairId t, ∃ j : Fin gBits, k = fstBit i + aBits + j.val) ∨
    (∃ i : PairId t, ∃ j : Fin bBits, k = sndBit i + j.val) ∨
    (∃ i : Fin t, ∃ j : Fin bBits, k = endBit i + j.val) := by
  have hl : k / bBits < 64*t := by unfold size bBits at hk; unfold bBits; omega
  rcases interval_cover _ hl with ⟨i,h₁,h₂⟩ | ⟨i,h₁⟩ | ⟨i,h₁⟩
  · have hh : fstBit i ≤ k ∧ k < fstBit i + aBits + gBits := by
      unfold bBits at h₁ h₂; unfold fstBit bBits aBits gBits; omega
    by_cases hn : k < fstBit i + aBits
    · exact .inl ⟨i,⟨k-fstBit i,by omega⟩,by dsimp only; omega⟩
    · right; left
      exact ⟨i,⟨k-(fstBit i+aBits),by omega⟩, by dsimp only; omega⟩
  · right; right; left
    have hh : sndBit i ≤ k ∧ k < sndBit i + bBits := by
      unfold bBits at h₁; unfold sndBit bBits; omega
    exact ⟨i,⟨k-sndBit i,by omega⟩,by dsimp only; omega⟩
  · right; right; right
    have hh : endBit i ≤ k ∧ k < endBit i + bBits := by
      unfold bBits at h₁; unfold endBit bBits; omega
    exact ⟨i,⟨k-endBit i,by omega⟩,by dsimp only; omega⟩

lemma recover {x y : Str (size t)} {a : ℕ}
    (h : ∀ d : Cut t, off d < a → bit x d = bit y d)
    (k : Fin (size t)) (hk : k.val < a) : x k = y k := by
  have first (i : PairId t) (ha : fstBit i < a) : listIn x i = listIn y i :=
    marks_ext (fun j => h (headAt i j) ha)
  suffices hh : Calendar.get x k.val = Calendar.get y k.val by simpa [Calendar.get] using hh
  rcases locate k.val k.isLt with ⟨i,j,hj⟩ | ⟨i,j,hj⟩ | ⟨i,j,hj⟩ | ⟨i,j,hj⟩
  · rw [hj]
    exact congrFun (first i (by omega)) j
  · have hh : G.word (fillIn x i) = G.word (fillIn y i) :=
      funext (fun z => h (fillAt i z) (show fstBit i < a by omega))
    rw [hj]
    exact congrFun (G.inj hh) j
  · have hl : sndBit i < a := by omega
    have he := first i ((prior i).trans hl)
    have hh : ∀ z : Fin span, readAt (word (listIn x i) (placeIn x i)) z =
        readAt (word (listIn y i) (placeIn y i)) z := fun z => h (bodyAt i z) hl
    rw [he] at hh
    rw [hj]
    exact congrFun (word_ext hh) j
  · have hh : B.word (tailIn x i) = B.word (tailIn y i) :=
      funext (fun z => h (tailAt i z) (show endBit i < a by omega))
    rw [hj]
    exact congrFun (B.inj hh) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover (a:=size t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Str (size t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := part y (off d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < off d
    · exact recover (a:=off d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - off d < price d := by unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [part, Nat.add_sub_of_le (le_of_not_gt hk), Calendar.get] using hh

end
end LowerHalf.Masks
