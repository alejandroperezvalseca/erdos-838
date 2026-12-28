module
public import Strips.Price

@[expose] public section
/-! Products of projected corridors. All panels use the same pair of residues. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {ι J : Type*}

structure Board (ι J : Type*) where
  A : J → ℕ
  B : J → ℕ
  panel : J → ι → Pattern
  lower : ∀ r x, Lower (panel r x)

namespace Board
variable (D : Board ι J) {U V S : Finset ι} {r : J} {s : ℕ}

def hull (S : Finset ι) (r : J) : Region where
  lo i j := S.Nonempty ∧ ∀ x ∈ S, D.panel r x i j
  hi i j := ∃ x ∈ S, D.panel r x i j
  dlo := by
    rintro _ _ _ _ h1 h2 ⟨hne,h⟩
    exact ⟨hne, fun x hx ↦ D.lower r x h1 h2 (h x hx)⟩
  dhi := by
    rintro _ _ _ _ h1 h2 ⟨x,hx,h⟩
    exact ⟨x,hx,D.lower r x h1 h2 h⟩
  fit := by
    rintro i j ⟨⟨x,hx⟩,h⟩
    exact ⟨x,hx,h x hx⟩

def Square (s : ℕ) (r : J) (U V : Finset ι) : Prop :=
  ∃ a b : ℕ, a+s ≤ D.A r ∧ b+s ≤ D.B r ∧
    (∀ x ∈ U, ¬ D.panel r x (a+1) (b+1)) ∧ ∀ y ∈ V, D.panel r y (a+s) (b+s)

variable [Fintype J] [DecidableEq J]

def box (S : Finset ι) (s i j : ℕ) : Finset (J → Pattern) :=
  Fintype.piFinset (fun r ↦ (D.hull S r).gallery s (D.A r-i) s (D.B r-j))

theorem mem_box (hs : 0 < s) {i j : ℕ} {p : J → Pattern} :
    p ∈ D.box S s i j ↔ ∀ r, Fits (D.hull S r)
      (axis s (D.A r-i)) (axis s (D.B r-j)) (p r) := by
  simp only [box,Fintype.mem_piFinset,Region.mem_gallery _ hs]

theorem box_mono (hs : 0 < s) (hU : U.Nonempty) (hu : U ⊆ S) (i j : ℕ) :
    D.box U s i j ⊆ D.box S s i j := by
  intro p hp
  rw [D.mem_box hs] at hp ⊢
  intro r
  exact ⟨(hp r).inside, (hp r).down,
    fun x hx y hy h ↦ (hp r).fromLo x hx y hy ⟨hU, fun z hz ↦ h.2 z (hu hz)⟩, by
      intro x y he
      obtain ⟨z,hz,h⟩ := (hp r).toHi x y he
      exact ⟨z,hu hz,h⟩⟩

theorem box_pos (hs : 0 < s) (S : Finset ι) (i j : ℕ) :
    0 < ((D.box S s i j).card : ℝ) := by
  rw [box,Fintype.card_piFinset, Nat.cast_prod]
  exact prod_pos fun r _ ↦ Region.gallery_pos _ hs _ _ _

def Apart (s : ℕ) (U V : Finset ι) : Prop :=
  ∀ i < s, ∀ j < s, Disjoint (D.box U s i j) (D.box V s i j)

theorem apart_symm (h : D.Apart s U V) : D.Apart s V U :=
  fun i hi j hj ↦ (h i hi j hj).symm

theorem apart_of_square (h : D.Square s r U V) (hne : V.Nonempty) : D.Apart s U V := by
  obtain ⟨a,b,ha,hb,hA,hB⟩ := h
  intro i hi j hj
  have hs : 0 < s := Nat.zero_lt_of_lt hi
  obtain ⟨x,hx,hax,hxa⟩ := axis_hit hi ha
  obtain ⟨y,hy,hby,hyb⟩ := axis_hit hj hb
  refine disjoint_left.mpr ?_
  intro p hp hq
  have hw := ((D.mem_box hs).mp hq r).fromLo x hx y hy
    ⟨hne, fun z hz ↦ D.lower r z hxa hyb (hB z hz)⟩
  obtain ⟨z,hz,hh⟩ := ((D.mem_box hs).mp hp r).toHi x y hw
  exact hA z hz (D.lower r z hax hby hh)

def total (S : Finset ι) (s : ℕ) :=
  ∑ j ∈ range s, ∑ i ∈ range s, logb 2 ((D.box S s i j).card : ℝ)

theorem total_eq (hs : 0 < s) (S : Finset ι) :
    D.total S s = ∑ r, (D.hull S r).price (D.A r) (D.B r) s s := by
  unfold total Region.price
  simp only [box,Fintype.card_piFinset,Nat.cast_prod,
    logb_prod _ _ (fun r _ ↦ (Region.gallery_pos _ hs _ _ _).ne')]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]

theorem total_mono {a : ℕ} (hs : 0 < s) (ha : s ≤ a) (S : Finset ι) :
    D.total S s ≤ D.total S a := by
  rw [D.total_eq hs, D.total_eq (hs.trans_le ha)]
  exact sum_le_sum fun r _ ↦ Region.price_mono _ hs ha hs ha _ _

theorem total_upper (hs : 0 < s) (S : Finset ι) :
    D.total S s ≤ (s:ℝ) * ∑ r, ((D.A r:ℝ) + (D.B r:ℝ)) := by
  rw [D.total_eq hs, mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  rw [mul_add]
  exact Region.price_bound _ hs _ _ _

end Board

end Mesh838.Corridor
