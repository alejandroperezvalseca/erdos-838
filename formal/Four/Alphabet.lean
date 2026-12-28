import Four.Separation
import Four.Capacity
import Masks.Alphabet

/-! Each block encodes two fixed-length messages. -/
namespace LowerHalf.Four.Scale
open LowerHalf.Masks (Str readAt read_ext read_some bool_total)
noncomputable section

structure Alphabet (s : Scale) where
  lists : Str s.early → List ℕ
  texts : Str s.early → Str s.late → List Bool
  li : Function.Injective lists
  ti : ∀ x, Function.Injective (texts x)
  len : ∀ x, (lists x).length = 995*s.copies
  index : ∀ x, (lists x).sum = 1495*s.copies
  ok : ∀ x y, texts x y ∈ choices s.q (lists x)

theorem alphabet_exists (s : Scale) : Nonempty (Alphabet s) := by
  obtain ⟨S,hS,hs⟩ := s.lists
  have hcard (a) : Fintype.card (Str a) = 2^a := by simp [Str]
  obtain ⟨j,hj⟩ := Function.Embedding.exists_of_card_le_finset
    ((hcard s.early).le.trans hS)
  have he (x : Str s.early) :
      ∃ k : Str s.late ↪ List Bool, Set.range k ⊆ ↑(choices s.q (j x)) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [hcard,choices_card]
    exact (hs _ (hj ⟨x,rfl⟩)).2.2
  choose k hk using he
  exact ⟨⟨j,fun x => k x,j.injective, fun x => (k x).injective,
    fun x => (hs _ (hj ⟨x,rfl⟩)).1, fun x => (hs _ (hj ⟨x,rfl⟩)).2.1,
    fun x y => hk x ⟨y,rfl⟩⟩⟩

variable (s : Scale)

def book := Classical.choice (alphabet_exists s)
def word (x : Str s.early) (y : Str s.late) := s.book.texts x y
def marks (x : Str s.early) := mask s.q (s.book.lists x)
def bound (b : Bool) :=
  if b then 2*s.q*(1495*s.copies) else 3*s.q*(995*s.copies)

theorem pos : 0 < s.q := by cases s <;> decide

theorem bound_sum : s.bound true + s.bound false = s.span := by
  simp [bound,span]; ring

lemma marks_len (x) : (s.marks x).length = s.span := by
  rw [marks,mask_length s.pos,widthList,s.book.len,s.book.index]
  exact s.bound_sum

lemma word_len (x y) : (s.word x y).length = s.span := by
  rw [word,(choice_data (s.book.ok x y)).1,widthList,s.book.len,s.book.index]
  exact s.bound_sum

lemma word_count (x y b) : (s.word x y).count b = s.bound b := by
  have h := choice_data (s.book.ok x y)
  cases b
  · rw [word,h.2.2,s.book.len]; rfl
  · rw [word,h.2.1,s.book.index]; rfl

lemma marks_ext {x x' : Str s.early}
    (h : ∀ i : Fin s.span, readAt (s.marks x) i = readAt (s.marks x') i) : x = x' :=
  s.book.li (mask_inj s.pos (read_ext (s.marks_len _) (s.marks_len _) h))

lemma word_ext {x : Str s.early} {y y' : Str s.late}
    (h : ∀ i : Fin s.span, readAt (s.word x y) i = readAt (s.word x y') i) : y = y' :=
  s.book.ti x (read_ext (s.word_len _ _) (s.word_len _ _) h)

lemma advance {x x' : Str s.early} {y y' : Str s.late} (b : Bool) (i : Fin s.span)
    (h₀ : readAt (s.marks x) i = !b) (h₁ : readAt (s.marks x') i = b)
    (hp : ∀ k : Fin s.span, k.val < i.val → readAt (s.marks x) k = readAt (s.marks x') k) :
    ((s.word x y).take (i.val+1)).count b + s.cost ≤
      ((s.word x' y').take (i.val+1)).count b := by
  have hm (x) : i.val < (s.marks x).length := by rw [marks_len]; exact i.isLt
  have he : ∀ z < i.val, (s.marks x)[z]? = (s.marks x')[z]? := by
    intro z hz
    rw [read_some (hz.trans (hm x)),read_some (hz.trans (hm x'))]
    exact congrArg some (hp ⟨z,hz.trans i.isLt⟩ hz)
  have ha := read_some (hm x)
  have hb := read_some (hm x')
  rw [h₀] at ha
  rw [h₁] at hb
  cases b
  · have hh := mask_gap s.pos (s.book.ok x' y') (s.book.ok x y) hb ha (fun _ hz => (he _ hz).symm)
    have h₃ := bool_total (s:=s.word x y) (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    have h₄ := bool_total (s:=s.word x' y') (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    unfold word at h₃ h₄ ⊢
    unfold cost
    omega
  · exact mask_gap s.pos (s.book.ok x y) (s.book.ok x' y') ha hb he

end
end LowerHalf.Four.Scale
