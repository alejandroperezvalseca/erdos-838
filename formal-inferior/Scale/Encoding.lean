module
public import Scale.Projection

/-! Encode a polygon by its centers, repeated centers and upper singletons. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

def side (S : Finset Label) (b : Bool) : Finset Point :=
  (S.filter fun q ↦ q.2 = b).image Prod.fst

theorem mem_side {S : Finset Label} {b : Bool} {x : Point} :
    x ∈ side S b ↔ (x,b) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨y,i⟩,hi,e⟩ := mem_image.mp h
    obtain ⟨hy,hb⟩ := mem_filter.mp hi
    change y = x at e
    change i = b at hb
    subst i y
    exact hy
  · intro h
    exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma side_card (S : Finset Label) (b : Bool) :
    (side S b).card = (S.filter fun q ↦ q.2 = b).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

lemma card_split (S : Finset Label) : S.card = (base S).card + (doubled S).card := by
  have hU : side S false ∪ side S true = base S := by
    ext x
    simp only [mem_union,mem_side,mem_base,Bool.exists_bool]
  have hI : side S false ∩ side S true = doubled S := by
    ext x
    simp only [mem_inter,mem_side,doubled,mem_filter,mem_base,Bool.exists_bool]
    tauto
  rw [← hU, ← hI, card_union_add_card_inter, side_card, side_card]
  simpa only [Bool.not_eq_false] using
    (card_filter_add_card_filter_not (s := S) (fun q ↦ q.2 = false)).symm

abbrev Description := Σ _ : Finset Point, Σ _ : Finset Point, Finset Point

def desc (S : Finset Label) : Description :=
  ⟨base S,doubled S,side S true \ doubled S⟩

def member (e : Description) (q : Label) : Prop :=
  q.1 ∈ e.1 ∧ (q.1 ∈ e.2.1 ∨ (q.2 = true ↔ q.1 ∈ e.2.2))

theorem mem_desc (S : Finset Label) (q : Label) : q ∈ S ↔ member (desc S) q := by
  rcases q with ⟨x,b⟩
  cases b <;>
    simp only [desc,member,mem_sdiff,mem_side,doubled,mem_filter,mem_base,
      Bool.exists_bool,Bool.false_eq_true] <;> tauto

theorem desc_inj : Function.Injective desc := by
  intro S T h
  ext q
  exact (mem_desc S q).trans (h ▸ (mem_desc T q).symm)

def allowed (P : Finset Point) : Finset Description :=
  (polygons P).sigma fun R ↦ (ends R).powerset.sigma fun D ↦ (R \ D).powerset

theorem code_valid {S : Finset Label} {P : Finset Point} {d : ℝ}
    (hn : NoThree (P : Set Point)) (hf : Set.InjOn Prod.fst (P : Set Point))
    (hd : 0 < d) (hs : Stable P d) (h : S ⊆ pairs P)
    (he : Extreme (S.image (copies d) : Set Point)) :
    desc S ∈ allowed P := by
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (base_subset h),
    base_extreme hn hf hs h he⟩,mem_sigma.mpr
    ⟨mem_powerset.mpr (doubled_sub hn hd hs h he),mem_powerset.mpr ?_⟩⟩
  intro x hx
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_base.mpr ⟨true,mem_side.mp hu⟩,hv⟩

end LowerHalf.Weighted
