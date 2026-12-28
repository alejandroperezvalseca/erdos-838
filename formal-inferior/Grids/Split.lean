module
public import Grids.Fibres

@[expose] public section
/-! Partitions forced by an upper bound on low-cost connected components. -/
noncomputable section
namespace Mesh838
open Finset Real
open scoped Classical

variable {ι α β γ : Type*}

def Linked (s : Finset ι) (d : ι → ι → ℝ) (h : ℝ) : Prop :=
  ∀ C : ι → Prop, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → d x y ≤ h → (C x ↔ C y)) →
    ∀ x ∈ s, ∀ y ∈ s, C x → C y

def Decodes (s : Finset ι) (d : ι → ι → ℝ) (h : ℝ) (f : ι → α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → d x y ≤ h

def Budget (s : Finset ι) (d : ι → ι → ℝ) (p w : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ t : Finset ι, t ⊆ s → Linked t d h →
    (t.card : ℝ) ≤ (2:ℝ) ^ (p*h+w)

theorem corner_linked {s : Finset ι} {d : ι → ι → ℝ} {h : ℝ} {f : ι → α}
    {g : ι → β} (hf : Decodes s d h f) (hg : Decodes s d h g)
    {y : ι} (hy : y ∈ s) :
    Linked (corner s f g y) d h := by
  intro C hc
  have he : ∀ z ∈ corner s f g y, C z ↔ C y := by
    intro z hz
    obtain ⟨hzs, x, hx, hfxy, hgxz⟩ := mem_filter.mp hz
    have hx' : x ∈ corner s f g y :=
      mem_filter.mpr ⟨hx, x, hx, hfxy, rfl⟩
    have hy' : y ∈ corner s f g y :=
      mem_filter.mpr ⟨hy, y, hy, rfl, rfl⟩
    apply Iff.trans (b := C x)
    · by_cases eq : x = z
      · rw [eq]
      exact (hc x hx' z hz eq (hg x hx z hzs eq hgxz)).symm
    · by_cases eq : x = y
      · rw [eq]
      exact hc x hx' y hy' eq (hf x hx y hy eq hfxy)
  exact fun a ha b hb ↦ (he b hb).mpr ∘ (he a ha).mp

theorem merge {s : Finset ι} {d : ι → ι → ℝ} {p w h : ℝ} {f : ι → α}
    {g : ι → β} {k : ι → γ}
    (hb : Budget s d p w) (hh : 0 < h) (hf : Decodes s d h f) (hg : Decodes s d h g)
    (hk : ∀ x y, f x = f y → g x = g y → k x = k y) :
    score s f + score s g ≤ score s k + (s.card : ℝ) * (p*h+w) := by
  have hu := score_combine (s:=s) f g (b:=p*h+w) (fun y hy ↦
    hb h hh _ (filter_subset _ _) (corner_linked hf hg hy))
  refine hu.trans (add_le_add_left (score_mono ?_) _)
  exact fun x _ y _ hxy ↦ hk x y (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2

theorem merge3 {s : Finset ι} {d : ι → ι → ℝ} {p w h : ℝ} {f g k : ι → α}
    {u : ι → β} (hb : Budget s d p w) (hh : 0 < h) (hf : Decodes s d h f)
    (hg : Decodes s d h g) (hk : Decodes s d h k)
    (he : ∀ x y, f x = f y → g x = g y → k x = k y → u x = u y) :
    score s f + score s g + score s k ≤ score s u + 2 * (s.card:ℝ) * (p*h+w) := by
  let v := fun x ↦ (f x, g x)
  have hv : Decodes s d h v := fun x hx y hy hne hxy ↦
    hf x hx y hy hne (Prod.mk.inj hxy).1
  have h1 := merge (k:=v) hb hh hf hg (fun _ _ hp hq ↦ Prod.ext hp hq)
  have h2 := merge (k:=u) hb hh hv hk
    (fun x y hxy ↦ he x y (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2)
  linarith

theorem score_eq_zero {s : Finset ι} {d : ι → ι → ℝ}
    {h : ℝ} {f : ι → α} (hf : Decodes s d h f)
    (hmin : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → h < d x y) :
    score s f = 0 := by
  refine sum_eq_zero fun x hx ↦ ?_
  have eq : fibre s f x = {x} := by
    ext y
    rw [mem_fibre, mem_singleton]
    exact ⟨fun hxy ↦ by
      by_contra hn
      exact (hmin y hxy.1 x hx hn).not_ge (hf y hxy.1 x hx hn hxy.2), by
        rintro rfl; exact ⟨hx, rfl⟩⟩
  simp [mass, eq]

end Mesh838
