import Masks.Separation
import Masks.Certified
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! Encoding ordinary input bits into masks and expansions. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

abbrev Str (n : ℕ) := Fin n → Bool

def readAt (s : List Bool) (i : ℕ) := s[i]?.getD false

lemma read_some {s : List Bool} {i : ℕ} (hi : i < s.length) :
    s[i]? = some (readAt s i) := by
  simp [readAt,List.getElem?_eq_getElem hi]

lemma read_ext {s t : List Bool} {n : ℕ} (hs : s.length = n) (ht : t.length = n)
    (h : ∀ i : Fin n, readAt s i = readAt t i) : s = t := by
  apply List.ext_getElem (hs.trans ht.symm)
  intro i hi hj
  simpa only [readAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    using h ⟨i,hi.trans_eq hs⟩

lemma read_prefix {s t : List Bool} {n : ℕ} (hs : n ≤ s.length) (ht : n ≤ t.length)
    (h : ∀ i < n, readAt s i = readAt t i) : s.take n = t.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one,List.take_add_one, ih (by omega) (by omega) (fun i hi => h i (by omega)),
        read_some hs,read_some ht,h n (by omega)]

lemma weight_next {s : List Bool} {i : ℕ} (h : i < s.length) (b : Bool) :
    (s.take (i+1)).count b = (s.take i).count b + (if readAt s i = b then 1 else 0) := by
  rw [List.take_add_one,read_some h,List.count_append]
  simp [List.count_cons]

lemma bool_total {s : List Bool} {i : ℕ} (h : i ≤ s.length) :
    (s.take i).count true + (s.take i).count false = i := by
  have aux (w : List Bool) : w.count true + w.count false = w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  rw [aux,List.length_take_of_le h]

structure Alphabet where
  lists : Str aBits → List ℕ
  texts : Str aBits → Str bBits → List Bool
  li : Function.Injective lists
  ti : ∀ x, Function.Injective (texts x)
  len : ∀ x, (lists x).length = nSym
  index : ∀ x, (lists x).sum = nIndex
  ok : ∀ x y, texts x y ∈ choices (lists x)

theorem alphabet_exists : Nonempty Alphabet := by
  obtain ⟨S,hS,hs⟩ := certified
  have hcard (a) : Fintype.card (Str a) = 2^a := by simp [Str]
  obtain ⟨j,hj⟩ := Function.Embedding.exists_of_card_le_finset
    ((hcard aBits).le.trans hS)
  have he (x : Str aBits) : ∃ k : Str bBits ↪ List Bool, Set.range k ⊆ ↑(choices (j x)) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [hcard,choices_card]
    exact (hs _ (hj ⟨x,rfl⟩)).2.2.1
  choose k hk using he
  exact ⟨⟨j,fun x => k x,j.injective, fun x => (k x).injective,
    fun x => (hs _ (hj ⟨x,rfl⟩)).1, fun x => (hs _ (hj ⟨x,rfl⟩)).2.1,
    fun x y => hk x ⟨y,rfl⟩⟩⟩

def book := Classical.choice alphabet_exists

def word (x : Str aBits) (y : Str bBits) := book.texts x y
def marks (x : Str aBits) := mask (book.lists x)
def bound (b : Bool) : ℕ := if b then 2*nIndex else 3*nSym

lemma marks_len (x) : (marks x).length = span := by
  rw [marks,mask_length,book.len,book.index]; rfl

lemma word_len (x y) : (word x y).length = span := by
  rw [word,(choice_data (book.ok x y)).1,book.len,book.index]; rfl

lemma word_count (x y b) : (word x y).count b = bound b := by
  have h := choice_data (book.ok x y)
  cases b
  · rw [word,h.2.2,book.len]; rfl
  · rw [word,h.2.1,book.index]; rfl

lemma marks_ext {x x' : Str aBits}
    (h : ∀ i : Fin span, readAt (marks x) i = readAt (marks x') i) : x = x' :=
  book.li (mask_inj (read_ext (marks_len _) (marks_len _) h))

lemma word_ext {x : Str aBits} {y y' : Str bBits}
    (h : ∀ i : Fin span, readAt (word x y) i = readAt (word x y') i) : y = y' :=
  book.ti x (read_ext (word_len _ _) (word_len _ _) h)

lemma advance {x x' : Str aBits} {y y' : Str bBits} (b : Bool) (i : Fin span)
    (h₀ : readAt (marks x) i = !b) (h₁ : readAt (marks x') i = b)
    (hp : ∀ k : Fin span, k.val < i.val → readAt (marks x) k = readAt (marks x') k) :
    ((word x y).take (i.val+1)).count b + 2 ≤ ((word x' y').take (i.val+1)).count b := by
  have hm (x) : i.val < (marks x).length := by rw [marks_len]; exact i.isLt
  have he : ∀ z < i.val, (marks x)[z]? = (marks x')[z]? := by
    intro z hz
    rw [read_some (hz.trans (hm x)),read_some (hz.trans (hm x'))]
    exact congrArg some (hp ⟨z,hz.trans i.isLt⟩ hz)
  have ha := read_some (hm x)
  have hb := read_some (hm x')
  rw [h₀] at ha
  rw [h₁] at hb
  cases b
  · have hh := mask_gap (book.ok x' y') (book.ok x y) hb ha (fun _ hz => (he _ hz).symm)
    have h₃ := bool_total (s:=word x y) (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    have h₄ := bool_total (s:=word x' y') (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    unfold word at h₃ h₄ ⊢
    omega
  · exact mask_gap (book.ok x y) (book.ok x' y') ha hb he

end
end LowerHalf.Masks
