import Four.Order
import Four.Alphabet
import LowerHalf.Cost

/-! No freedom is left in the message prefix once the earlier bits are fixed. -/
namespace LowerHalf.Four
open LowerHalf.Masks (Str readAt)
noncomputable section

variable {t : ℕ}

def control (x : Str (size t)) (i : Idx t) (s : Scale) :=
  Calendar.part x (first i + before s) s.early
def dataIn (x : Str (size t)) (i : Idx t) (s : Scale) :=
  Calendar.part x (later i s) s.late
def tape (i : Idx t) (s : Scale) (x : Str (size t)) :=
  s.word (control x i s) (dataIn x i s)

def bit (x : Str (size t)) : Cut t → Bool
  | (i,⟨s,j,true⟩) => readAt (s.marks (control x i s)) j.val
  | (i,⟨s,j,false⟩) => readAt (tape i s x) j.val

lemma bit_head (x : Str (size t)) (i : Idx t) (s : Scale) (j : Fin s.span) :
    bit x (headAt i s j) = readAt (s.marks (control x i s)) j.val := rfl
lemma bit_body (x : Str (size t)) (i : Idx t) (s : Scale) (j : Fin s.span) :
    bit x (bodyAt i s j) = readAt (tape i s x) j.val := rfl

lemma from_before {u p j k a : ℕ} (hk : k < a) (hj : k = u+p+j) : u < a := by omega
lemma from_later {u j k a : ℕ} (hk : k < a) (hj : k = u+j) : u < a := by omega

def agrees (x y : Str (size t)) (a : ℕ) :=
  ∀ d : Cut t, off d < a → bit x d = bit y d

lemma same_header {x y : Str (size t)} {a : ℕ} (h : agrees x y a)
    (i : Idx t) (s : Scale) (ha : first i < a) : control x i s = control y i s := by
  apply s.marks_ext
  intro j
  have hh := h (headAt i s j) ha
  rw [bit_head,bit_head] at hh
  exact hh

lemma same_body {x y : Str (size t)} {a : ℕ} (h : agrees x y a)
    (i : Idx t) (s : Scale) (hl : later i s < a) : dataIn x i s = dataIn y i s := by
  apply s.word_ext (x:=control x i s)
  intro j
  have hh := h (bodyAt i s j) hl
  rw [bit_body,bit_body,tape,tape] at hh
  rw [← same_header h i s ((prior i s).trans hl)] at hh
  exact hh

lemma part_get {n p d : ℕ} {x y : Str n}
    (h : Calendar.part x p d = Calendar.part y p d) (j : Fin d) :
    Calendar.get x (p+j.val) = Calendar.get y (p+j.val) := congrFun h j

lemma recover {x y : Str (size t)} {a : ℕ}
    (h : ∀ d : Cut t, off d < a → bit x d = bit y d)
    (k : Fin (size t)) (hk : k.val < a) : x k = y k := by
  suffices hh : Calendar.get x k.val = Calendar.get y k.val by simpa [Calendar.get] using hh
  rcases locate k.val k.isLt with ⟨i,s,j,hj⟩ | ⟨i,s,j,hj⟩
  · rw [hj]
    exact part_get (p:=first i + before s) (d:=s.early)
      (same_header h i s (from_before hk hj)) j
  · rw [hj]
    exact part_get (p:=later i s) (d:=s.late)
      (same_body h i s (from_later hk hj)) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover (a:=size t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Str (size t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := Calendar.part y (off d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < off d
    · exact recover (a:=off d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - off d < price d := by
        have hle : size t ≤ virtual t := by unfold size virtual unit; omega
        unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [Calendar.part, Nat.add_sub_of_le (le_of_not_gt hk), Calendar.get] using hh

end
end LowerHalf.Four
