module
public import Strips.Words

@[expose] public section
/-! Height vectors and traces of lower sets in the product of two chains. -/
noncomputable section
namespace Mesh838.Corridor
open Finset
open scoped Classical

abbrev Pattern := ℕ → ℕ → Prop

def Lower (D : Pattern) : Prop :=
  ∀ ⦃x y v w⦄, x ≤ v → y ≤ w → D v w → D x y

structure Region where
  lo : Pattern
  hi : Pattern
  dlo : Lower lo
  dhi : Lower hi
  fit : ∀ i j, lo i j → hi i j

def flip (D : Pattern) : Pattern := fun x y ↦ D y x

def Region.trans (R : Region) : Region where
  lo := flip R.lo
  hi := flip R.hi
  dlo := fun _ _ _ _ hx hy h ↦ R.dlo hy hx h
  dhi := fun _ _ _ _ hx hy h ↦ R.dhi hy hx h
  fit := fun _ _ ↦ R.fit _ _

def rk (Y : Finset ℕ) (y : ℕ) := (Y.filter (fun z ↦ y ≤ z)).card

def ht (Y : Finset ℕ) (p : Pattern) (x : ℕ) :=
  (Y.filter (fun y ↦ ¬ p x y)).card

variable {X Y : Finset ℕ} {p q : Pattern} {x y z i j a b : ℕ}

theorem ht_le (Y : Finset ℕ) (p : Pattern) (x : ℕ) : ht Y p x ≤ Y.card :=
  card_le_card (filter_subset _ _)

theorem ht_anti (hp : ∀ y ∈ Y, p x y → q i y) : ht Y q i ≤ ht Y p x := by
  refine card_le_card ?_
  intro y hy
  obtain ⟨hy,hq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,mt (hp y hy) hq⟩

theorem rk_anti (h : y ≤ z) (Y : Finset ℕ) : rk Y z ≤ rk Y y := by
  refine card_le_card ?_
  intro i hi
  obtain ⟨hi,hz⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h.trans hz⟩

theorem rk_strict (hy : y ∈ Y) (hz : y < z) : rk Y z < rk Y y := by
  refine card_lt_card ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hz.le.trans h⟩
  · intro h
    exact hz.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hy,le_rfl⟩))).2

theorem rk_inj (Y : Finset ℕ) : Set.InjOn (rk Y) (↑Y) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim ((rk_strict hi he).ne h.symm)
  · exact he
  · exact False.elim ((rk_strict hj he).ne h)

theorem rk_image (Y : Finset ℕ) : Y.image (rk Y) = Icc 1 Y.card := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,
      card_le_card (filter_subset _ _)⟩
  · rw [card_image_of_injOn (rk_inj Y),Nat.card_Icc]
    omega

theorem ht_iff (hy : y ∈ Y)
    (hp : ∀ i ∈ Y, ∀ j ∈ Y, i ≤ j → p x j → p x i) :
    p x y ↔ ht Y p x < rk Y y := by
  constructor
  · intro h
    apply card_lt_card
    constructor
    · intro i hi
      obtain ⟨hi,hp'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,le_of_not_gt fun hlt ↦ hp' (hp _ hi _ hy hlt.le h)⟩
    · intro hh
      exact (mem_filter.mp (hh (mem_filter.mpr ⟨hy,le_rfl⟩))).2 h
  · contrapose!
    intro h
    refine card_le_card ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,mt (hp _ hy _ hz he) h⟩

def paint (X Y : Finset ℕ) (v : ℕ → ℕ) : Pattern :=
  fun i j ↦ i ∈ X ∧ j ∈ Y ∧ v i < rk Y j

theorem ht_paint {v : ℕ → ℕ} (hx : x ∈ X) (hv : v x ≤ Y.card) :
    ht Y (paint X Y v) x = v x := by
  have hc : (Y.filter fun y ↦ ¬paint X Y v x y).image (rk Y) = Icc 1 (v x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,
        le_of_not_gt (fun h ↦ hp ⟨hx,hi,h⟩)⟩
    · intro hz
      obtain ⟨h1,h2⟩ := mem_Icc.mp hz
      have hh : z ∈ Y.image (rk Y) := by
        rw [rk_image]
        exact mem_Icc.mpr ⟨h1,h2.trans hv⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,fun h ↦ h2.not_gt h.2.2⟩,rfl⟩
  have hcard := congrArg Finset.card hc
  rw [card_image_of_injOn ((rk_inj Y).mono (by exact_mod_cast filter_subset _ _)),
    Nat.card_Icc] at hcard
  unfold ht
  simpa using hcard

def Region.walls (R : Region) (Y : Finset ℕ) : Walls where
  l i := if i=0 then 0 else ht Y R.hi i
  u i := ht Y R.lo i
  left := by
    intro i j hij
    by_cases h : i=0
    · simp [h]
    · have h' : j ≠ 0 := by omega
      simp only [ite_eq_right h,ite_eq_right h']
      exact ht_anti (fun _ _ hp ↦ R.dhi hij le_rfl hp)
  right := fun _ _ hij ↦ ht_anti (fun _ _ hp ↦ R.dlo hij le_rfl hp)
  fit := by
    intro i
    split
    · exact Nat.zero_le _
    · exact ht_anti (fun _ _ ↦ R.fit _ _)
  start := by simp

structure Fits (R : Region) (X Y : Finset ℕ) (D : Pattern) : Prop where
  inside : ∀ i j, D i j → i ∈ X ∧ j ∈ Y
  down : ∀ i ∈ X, ∀ j ∈ Y, ∀ v w, i ≤ v → j ≤ w → D v w → D i j
  fromLo : ∀ i ∈ X, ∀ j ∈ Y, R.lo i j → D i j
  toHi : ∀ i j, D i j → R.hi i j

variable {R : Region}

theorem Fits.trans (h : Fits R X Y p) : Fits R.trans Y X (flip p) where
  inside _ _ h' := (h.inside _ _ h').symm
  down _ hi _ hj _ _ hu hv h' := h.down _ hj _ hi _ _ hv hu h'
  fromLo _ hi _ hj h' := h.fromLo _ hj _ hi h'
  toHi _ _ h' := h.toHi _ _ h'

theorem Fits.good (h : Fits R X Y p) (b : ℕ) (hb : ∀ i ∈ X, ht Y R.lo i ≤ b) :
    (R.walls Y).Good X b (fun i ↦ if i ∈ X then ht Y p i else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hu : ht Y p i ≤ ht Y R.lo i := ht_anti (fun j hj ↦ h.fromLo i hi j hj)
    simp only [ite_eq_left hi]
    refine ⟨?_,hu,hu.trans (hb _ hi)⟩
    change (if i=0 then 0 else ht Y R.hi i) ≤ _
    split
    · exact Nat.zero_le _
    · exact ht_anti (fun j _ ↦ h.toHi i j)
  · intro i hi j hj hij
    simp only [ite_eq_left hi,ite_eq_left hj]
    exact ht_anti fun k hk ↦ h.down _ hi _ hk _ _ hij le_rfl
  · intro i hi
    simp [hi]

theorem Fits.restore (h : Fits R X Y p) :
    paint X Y (fun i ↦ if i ∈ X then ht Y p i else 0) = p := by
  funext i j
  apply propext
  constructor
  · rintro ⟨hi,hj,he⟩
    simp only [ite_eq_left hi] at he
    exact (ht_iff hj (fun _ hv _ _ ↦ h.down _ hi _ hv _ _ le_rfl)).mpr he
  · intro hp
    obtain ⟨hi,hj⟩ := h.inside _ _ hp
    refine ⟨hi,hj,?_⟩
    simp only [ite_eq_left hi]
    exact (ht_iff hj (fun _ hv _ _ ↦ h.down _ hi _ hv _ _ le_rfl)).mp hp

theorem fits_paint {v : ℕ → ℕ} (h : (R.walls Y).Good X b v)
    (hx : ∀ i ∈ X, i ≠ 0) : Fits R X Y (paint X Y v) where
  inside _ _ hp := ⟨hp.1,hp.2.1⟩
  down i hi j hj k z hik hjz pk :=
    ⟨hi,hj,lt_of_le_of_lt (h.2.1 _ hi _ pk.1 hik)
        (lt_of_lt_of_le pk.2.2 (rk_anti hjz Y))⟩
  fromLo i hi j hj hp := by
    refine ⟨hi,hj,lt_of_le_of_lt (h.1 _ hi).2.1 ?_⟩
    exact (ht_iff hj (fun _ _ _ _ ↦ R.dlo le_rfl)).mp hp
  toHi i j hp := by
    obtain ⟨hi,hj,hv⟩ := hp
    have hu := (h.1 i hi).1
    simp only [Region.walls,ite_eq_right (hx _ hi)] at hu
    exact (ht_iff hj (fun _ _ _ _ ↦ R.dhi le_rfl)).mpr (lt_of_le_of_lt hu hv)

theorem paint_inj (R : Region) (X Y : Finset ℕ) (b : ℕ) {v w : ℕ → ℕ}
    (hv : (R.walls Y).Good X b v) (hw : (R.walls Y).Good X b w)
    (he : paint X Y v = paint X Y w) : v = w := by
  funext i
  by_cases hi : i ∈ X
  · rw [← ht_paint hi ((hv.1 _ hi).2.1.trans (ht_le Y R.lo i)),he]
    exact ht_paint hi ((hw.1 _ hi).2.1.trans (ht_le Y R.lo i))
  · rw [hv.2.2 _ hi, hw.2.2 _ hi]

end Mesh838.Corridor
