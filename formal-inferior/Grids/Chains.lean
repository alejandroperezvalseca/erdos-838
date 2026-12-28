module
public import Grids.Projection
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section
/-! Weighted ranks along monotone-slope chains. -/
noncomputable section
namespace Mesh838
open Finset
open scoped Classical

variable {ι J : Type*}

def Between (X : ι → ℝ) (F : ι → ι → ℝ) : Prop :=
  ∀ i j k, X i < X j → X j < X k → F j k ≤ F i j →
    F j k < F i k ∧ F i k < F i j ∧ F j k < F i j

def Descending (X : ι → ℝ) (F : ι → ι → ℝ) (S : Finset ι) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, X p < X q → X q < X r → F q r < F p q

def Ends (X : ι → ℝ) (F : ι → ι → ℝ) (S : Finset ι) (i : ι) (t : ℝ) : Prop :=
  Descending X F S ∧ i ∈ S ∧ (∀ p ∈ S, X p ≤ X i) ∧
  ∀ p ∈ S, X p < X i → t ≤ F p i

theorem ends_one (X : ι → ℝ) (F : ι → ι → ℝ) (i : ι) (t : ℝ) :
    Ends X F {i} i t := by
  simp [Ends, Descending]

theorem ends_mono {X : ι → ℝ} {F : ι → ι → ℝ} {S : Finset ι} {i : ι}
    {s t : ℝ} (h : Ends X F S i t) (hst : s ≤ t) : Ends X F S i s :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp hpi ↦ hst.trans (h.2.2.2 p hp hpi)⟩

theorem ends_extend {X : ι → ℝ} {F : ι → ι → ℝ} {S : Finset ι} {i j : ι}
    (hi : Function.Injective X) (hb : Between X F) (hij : X i < X j)
    (h : Ends X F S i (F i j)) : Ends X F (insert j S) j (F i j) := by
  obtain ⟨hc, his, hmax, hf⟩ := h
  have hm : ∀ p ∈ insert j S, X p ≤ X j := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact le_rfl
    · exact (hmax p hp).trans hij.le
  refine ⟨?_, mem_insert_self _ _, hm, ?_⟩
  · intro p hp q hq r hr hpq hqr
    have hp' : p ∈ S := (mem_insert.mp hp).resolve_left (by
      intro he; subst p; exact (hm q hq).not_gt hpq)
    have hq' : q ∈ S := (mem_insert.mp hq).resolve_left (by
      intro he; subst q; exact (hm r hr).not_gt hqr)
    rcases mem_insert.mp hr with hr|hr
    · subst r
      rcases (hmax q hq').eq_or_lt with he|hl
      · have : q = i := hi he
        subst q
        exact (hb p i j hpq hij (hf p hp' hpq)).2.2
      · exact (hb q i j hl hij (hf q hq' hl)).2.1.trans
          (hc p hp' q hq' i his hpq hl)
    · exact hc p hp' q hq' r hr hpq hqr
  · intro p hp hpj
    rcases mem_insert.mp hp with h|h
    · subst p; exact False.elim (lt_irrefl _ hpj)
    rcases (hmax p h).eq_or_lt with he | hl
    · have : p = i := hi he
      subst p; exact le_rfl
    exact (hb p i j hl hij (hf p h hl)).1.le

def adj (X : ι → ℝ) (r : J) (R : ι → ι → J) (S : Finset ι) : Finset (ι × ι) :=
  (S ×ˢ S).filter fun z ↦ X z.1 < X z.2 ∧ R z.1 z.2 = r ∧
    ∀ w ∈ S, ¬ (X z.1 < X w ∧ X w < X z.2)

def wt (X : ι → ℝ) (r : J) (R : ι → ι → J) (d : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ z ∈ adj X r R S, d z.1 z.2

theorem wt_nonneg {X : ι → ℝ} {r : J} {R : ι → ι → J} {d : ι → ι → ℝ}
    (hd : ∀ i j, X i < X j → 0 ≤ d i j) (S : Finset ι) :
    0 ≤ wt X r R d S := by
  exact sum_nonneg fun z hz ↦ hd _ _ (mem_filter.mp hz).2.1

theorem wt_extend {X : ι → ℝ} {F : ι → ι → ℝ} {S : Finset ι} {i j : ι}
    {r : J} {R : ι → ι → J} {d : ι → ι → ℝ}
    (hd : ∀ i j, X i < X j → 0 ≤ d i j)
    (hij : X i < X j) (hr : R i j = r) (h : Ends X F S i (F i j)) :
    wt X r R d S + d i j ≤ wt X r R d (insert j S) := by
  obtain ⟨_, his, hm, _⟩ := h
  have hs : insert (i,j) (adj X r R S) ⊆ adj X r R (insert j S) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem his, mem_insert_self _ _⟩,
        hij, hr, ?_⟩
      intro w hw he
      rcases mem_insert.mp hw with rfl|hw
      · exact (lt_irrefl _) he.2
      · exact (hm w hw).not_gt he.1
    · obtain ⟨hz', hlt, hr', hadj⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz'
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem ha, mem_insert_of_mem hb⟩,
        hlt, hr', ?_⟩
      intro w hw he
      rcases mem_insert.mp hw with rfl|hw
      · exact ((hm _ hb).trans hij.le).not_gt he.2
      exact hadj w hw he
  have hn : (i,j) ∉ adj X r R S := fun hz ↦
    (hm j (mem_product.mp (mem_filter.mp hz).1).2).not_gt hij
  have hw := sum_le_sum_of_subset_of_nonneg (f := fun z ↦ d z.1 z.2) hs
    (fun z hz _ ↦ hd _ _ (mem_filter.mp hz).2.1)
  rw [sum_insert hn, add_comm] at hw
  exact hw

variable [Fintype ι]

theorem best_ends (X : ι → ℝ) (F : ι → ι → ℝ) (i : ι) (t : ℝ)
    (W : Finset ι → ℝ) :
    ∃ S, Ends X F S i t ∧ ∀ T, Ends X F T i t → W T ≤ W S := by
  let choices := univ.powerset.filter fun S ↦ Ends X F S i t
  have he : ∀ S, S ∈ choices ↔ Ends X F S i t := by
    intro S
    simp [choices]
  obtain ⟨S,hs,hm⟩ := exists_max_image choices W
    ⟨{i},(he _).mpr (ends_one X F i t)⟩
  exact ⟨S, (he _).mp hs, fun T ht ↦ hm T ((he _).mpr ht)⟩

end Mesh838
