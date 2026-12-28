module
public import Strips.Cover

@[expose] public section
/-! Replace each pair of uniform cells by mutually uniform representatives of their labels. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {ι κ α : Type*}

def Fan (f : κ → ι → Bool) (G : ι → Finset κ) (U V : Finset ι) : Prop :=
  ∀ x ∈ U, Flat f (G x) V

def Copy (L : ι → α) (U V : Finset ι) : Prop :=
  ∀ x ∈ U, ∃ y ∈ V, L x = L y

variable [Fintype α] [Nonempty α]
    {U V A B : Finset ι} {G : ι → Finset κ} {l n : ℕ}

def tuples (U : Finset ι) : Finset (α → ι) := Fintype.piFinset (fun _ ↦ U)

def support (a : α → ι) : Finset ι := univ.image a

omit [Nonempty α] in
theorem support_size (a : α → ι) : (support a).card ≤ Fintype.card α :=
  card_image_le.trans (card_univ.le)

theorem support_nonempty (a : α → ι) : (support a).Nonempty :=
  univ_nonempty.image _

omit [Nonempty α] in
theorem support_subset {a : α → ι} (h : a ∈ tuples U) : support a ⊆ U := by
  intro i hi
  obtain ⟨z,_,rfl⟩ := mem_image.mp hi
  exact Fintype.mem_piFinset.mp h z

omit [Nonempty α] in
theorem tuples_card (U : Finset ι) :
    (tuples (α:=α) U).card = U.card ^ Fintype.card α := by
  simp [tuples,Fintype.card_piFinset]

omit [Nonempty α] [Fintype α] in
theorem represent (L : ι → α) (hA : A.Nonempty) :
    ∃ a : α → ι, (∀ z, a z ∈ A) ∧ ∀ x ∈ A, L x = L (a (L x)) := by
  obtain ⟨x,hx⟩ := hA
  have hex : ∀ z, ∃ y ∈ A, (∃ i ∈ A, L i = z) → L y = z := by
    intro z
    by_cases h : ∃ i ∈ A, L i = z
    · obtain ⟨y,hy,he⟩ := h
      exact ⟨y,hy,fun _ ↦ he⟩
    exact ⟨x,hx,fun h' ↦ (h h').elim⟩
  choose a ha he using hex
  exact ⟨a,ha,fun i hi ↦ (he (L i) ⟨i,hi,rfl⟩).symm⟩

omit [Nonempty α] in
theorem copy_of_eq {L : ι → α} {a b : α → ι}
    (h : ∀ x ∈ A, L x = L (a (L x))) (he : (fun z ↦ L (b z)) = (fun z ↦ L (a z))) :
    Copy L A (support b) := by
  intro x hx
  exact ⟨b (L x),mem_image_of_mem _ (mem_univ _),(h x hx).trans (congrFun he _).symm⟩

def expense (α : Type*) [Fintype α] (l n : ℕ) :=
  Fintype.card (α → α) * Fintype.card (α → α) *
    ((n * Fintype.card α * 2 + 1) * (Fintype.card α * l))

theorem prepare_fans (L : ι → α) (f : κ → ι → Bool) (hG : ∀ x, (G x).card ≤ l)
    (hu : U.card ≤ 2^n) (hv : V.card ≤ 2^n) :
    ∃ C : Finset κ, C.card ≤ expense α l n ∧
    ∀ A ⊆ U, ∀ B ⊆ V, A.Nonempty → B.Nonempty → Flat f C A → Flat f C B →
      ∃ U' ⊆ U, ∃ V' ⊆ V, U'.Nonempty ∧ V'.Nonempty ∧ Copy L A U' ∧ Copy L B V' ∧
        Fan f G U' V' ∧ Fan f G V' U' := by
  let X := tuples (α:=α) U
  let Y := tuples (α:=α) V
  let M := fun a : α → ι ↦ (support a).biUnion G
  let d := n * Fintype.card α * 2 + 1
  have hsize : X.card * Y.card < 2 ^ d := by
    change (tuples (α:=α) U).card * (tuples (α:=α) V).card < _
    rw [tuples_card, tuples_card]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_left hv _)) ?_
    unfold d
    rw [← pow_mul,← sq,← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hM : ∀ a, (M a).card ≤ Fintype.card α * l := by
    intro a
    refine card_biUnion_le.trans ?_
    have hsum := sum_le_card_nsmul (support a) (fun x ↦ (G x).card) l (fun x _ ↦ hG x)
    exact hsum.trans (Nat.mul_le_mul_right l (support_size a))
  obtain ⟨C,hC,h⟩ := refine_pairs (fun a z ↦ L (a z)) hM hsize f support
  refine ⟨C,hC,?_⟩
  intro A ha B hb hA hB hfa hfb
  obtain ⟨a,ha',ea⟩ := represent L hA
  obtain ⟨b,hb',eb⟩ := represent L hB
  have ax : a ∈ X := Fintype.mem_piFinset.mpr (fun z ↦ ha (ha' z))
  have by' : b ∈ Y := Fintype.mem_piFinset.mpr (fun z ↦ hb (hb' z))
  obtain ⟨u,hu',v,hv',eu,ev,fu,fv⟩ := h a ax b by'
    (hfa.mono (Subset.refl _) (support_subset (Fintype.mem_piFinset.mpr ha')))
    (hfb.mono (Subset.refl _) (support_subset (Fintype.mem_piFinset.mpr hb')))
  refine ⟨_,support_subset hu',_,support_subset hv',support_nonempty _,support_nonempty _,
    copy_of_eq ea eu, copy_of_eq eb ev, ?_, ?_⟩
  · intro x hx
    exact fu.mono (fun _ hz ↦ mem_biUnion.mpr ⟨x,hx,hz⟩) (Subset.refl _)
  · intro x hx
    exact fv.mono (fun _ hz ↦ mem_biUnion.mpr ⟨x,hx,hz⟩) (Subset.refl _)

end Mesh838.Corridor
