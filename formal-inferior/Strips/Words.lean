module
public import Strips.Transfer

@[expose] public section
/-! Columns of one residue and all possible nondecreasing ordinates. -/

noncomputable section
namespace Mesh838.Corridor
open Finset
open scoped Classical

def axis (s x : ℕ) := (Icc 1 x).filter (fun i ↦ ∃ n : ℕ, x = i + s*n)

variable {s i j x : ℕ}

theorem mem_axis : i ∈ axis s x ↔ 0 < i ∧ ∃ n : ℕ, x = i + s*n := by
  simp only [axis,mem_filter,mem_Icc]
  constructor
  · exact fun h ↦ ⟨h.1.1,h.2⟩
  · rintro ⟨h,n,hx⟩
    exact ⟨⟨h,by omega⟩,n,hx⟩

theorem axis_le (h : i ∈ axis s x) : i ≤ x := (mem_Icc.mp (mem_filter.mp h).1).2

@[simp] theorem axis_zero (s : ℕ) : axis s 0 = ∅ := by
  ext i
  simp [axis]

theorem axis_recur (_hs : 0 < s) (hx : 0 < x) :
    axis s x = insert x (axis s (x-s)) := by
  ext i
  rw [mem_insert,mem_axis,mem_axis]
  constructor
  · rintro ⟨hi,_|n,h⟩
    · left; omega
    · rw [Nat.mul_succ] at h
      exact Or.inr ⟨hi,n,by omega⟩
  · rintro (rfl|⟨hi,n,h⟩)
    · exact ⟨hx,0,by simp⟩
    · exact ⟨hi,n+1,by rw [Nat.mul_succ]; omega⟩

theorem axis_prev_lt (hs : 0 < s) (hx : 0 < x) (hi : i ∈ axis s (x-s)) : i < x :=
  (axis_le hi).trans_lt (by omega)

theorem axis_hit {A r m : ℕ} (hr : r < s) (ha : m+s ≤ A) :
    ∃ i ∈ axis s (A-r), m < i ∧ i ≤ m+s := by
  have hs : 0 < s := by omega
  let d := A-r-(m+1)
  have ht := Nat.mod_add_div d s
  have hu := Nat.mod_lt d hs
  have hv : d = A-r-(m+1) := rfl
  refine ⟨m+1 + d%s, mem_axis.mpr ⟨by omega,d/s,by omega⟩,by omega,by omega⟩

namespace Walls

variable (W : Walls)

def Good (X : Finset ℕ) (b : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ X, W.l i ≤ f i ∧ f i ≤ W.u i ∧ f i ≤ b) ∧
  (∀ i ∈ X, ∀ j ∈ X, i ≤ j → f i ≤ f j) ∧
  (∀ i, i ∉ X → f i = 0)

def lbl (x j : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i ↦ if i = x then j else f i

def words (s x b : ℕ) : Finset (ℕ → ℕ) :=
  if _h : x = 0 ∨ s = 0 then {fun _ ↦ 0}
  else (Icc (W.l x) (min b (W.u x))).biUnion fun j ↦
        (words s (x-s) j).image (lbl x j)
termination_by x
decreasing_by omega

@[simp] theorem words_zero (s b : ℕ) : W.words s 0 b = {fun _ ↦ 0} := by
  rw [words,dite_eq_left (Or.inl rfl)]

theorem words_succ (b : ℕ) (hs : 0 < s) (hx : 0 < x) :
    W.words s x b =
      (Icc (W.l x) (min b (W.u x))).biUnion fun j ↦
        (W.words s (x-s) j).image (lbl x j) := by
  rw [words,dite_eq_right (by omega)]

theorem good_insert {X : Finset ℕ} {b : ℕ} {f : ℕ → ℕ}
    (hX : ∀ i ∈ X, i < x) (hj : j ∈ Icc (W.l x) (min b (W.u x))) :
    W.Good X j f → W.Good (insert x X) b (lbl x j f) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  obtain ⟨hb,hh⟩ := le_min_iff.mp hu
  rintro ⟨h1,h2,h3⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [lbl] using And.intro hl (And.intro hh hb)
    · rw [show lbl x j f i = f i by simp [lbl,(hX i hi).ne]]
      exact ⟨(h1 i hi).1,(h1 i hi).2.1,(h1 i hi).2.2.trans hb⟩
  · intro i hi k hk hik
    rcases mem_insert.mp hi with he|hii <;> rcases mem_insert.mp hk with he'|hkk
    · subst i; subst k; exact le_rfl
    · exact False.elim ((hX k hkk).not_ge (he ▸ hik))
    · subst k; simpa [lbl,(hX i hii).ne] using (h1 i hii).2.2
    · simpa [lbl,(hX i hii).ne,(hX k hkk).ne] using h2 i hii k hkk hik
  · intro i hi
    simp only [mem_insert,not_or] at hi
    simp [lbl,hi.1,h3 i hi.2]

theorem good_of_insert {X : Finset ℕ} {b : ℕ} {f : ℕ → ℕ}
    (hX : ∀ i ∈ X, i < x) (hf : W.Good (insert x X) b f) :
    f x ∈ Icc (W.l x) (min b (W.u x)) ∧ W.Good X (f x) (lbl x 0 f) := by
  have hx := mem_insert_self x X
  obtain ⟨hl,hu,hb⟩ := hf.1 x hx
  refine ⟨mem_Icc.mpr ⟨hl,le_min hb hu⟩,?_,?_,?_⟩
  · intro i hi
    have hi' : i ∈ insert x X := mem_insert_of_mem hi
    rw [show lbl x 0 f i = f i by simp [lbl,(hX i hi).ne]]
    exact ⟨(hf.1 i hi').1,(hf.1 i hi').2.1,hf.2.1 i hi' x hx (hX i hi).le⟩
  · intro i hi k hk hik
    simpa [lbl,(hX i hi).ne,(hX k hk).ne] using
      hf.2.1 i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hik
  · intro i hi
    by_cases h : i = x
    · simp [lbl,h]
    · simp [lbl,h,hf.2.2 i (by simp [h,hi])]

theorem mem_words (hs : 0 < s) (x b : ℕ) (f : ℕ → ℕ) :
    f ∈ W.words s x b ↔ W.Good (axis s x) b f := by
  induction x using Nat.strong_induction_on generalizing b f with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · simp [Good,funext_iff]
    rw [W.words_succ b hs hx,axis_recur hs hx]
    have hX : ∀ i ∈ axis s (x-s), i < x := fun _ h ↦ axis_prev_lt hs hx h
    constructor
    · intro hf
      obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact W.good_insert hX hj ((ih _ (by omega) _ _).mp hg)
    · intro hf
      obtain ⟨hj,hg⟩ := W.good_of_insert hX hf
      refine mem_biUnion.mpr ⟨f x,hj,mem_image.mpr
        ⟨lbl x 0 f,(ih _ (by omega) _ _).mpr hg,?_⟩⟩
      funext i
      by_cases h : i = x <;> simp [lbl,h]

theorem words_card (hs : 0 < s) (x b : ℕ) :
    ((W.words s x b).card : ℝ) = W.value s x b := by
  induction x using Nat.strong_induction_on generalizing b with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · simp
    rw [W.words_succ b hs hx,W.value_succ hs hx,step,card_biUnion]
    · rw [Nat.cast_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [card_image_of_injOn,ih _ (by omega : x-s<x)]
      intro f hf g hg he
      have hnx : x ∉ axis s (x-s) := fun h ↦ (axis_prev_lt hs hx h).ne rfl
      funext i
      by_cases h : i = x
      · subst i
        rw [((W.mem_words hs _ _ _).mp hf).2.2 x hnx,
            ((W.mem_words hs _ _ _).mp hg).2.2 x hnx]
      · simpa [lbl,h] using congrFun he i
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro f hf hg
      obtain ⟨p,_,rfl⟩ := mem_image.mp hf
      obtain ⟨q,_,he⟩ := mem_image.mp hg
      exact hij (by simpa [lbl] using congrFun he.symm x)

end Walls
end Mesh838.Corridor
