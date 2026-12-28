import LowerHalf.Basic

/-! A polygon is covered by a cup and a cap. -/
namespace LowerHalf
open Finset
noncomputable section

/-- Height on the chord from x to z above the abscissa of y. -/
def height (x y z : Point) : ℝ :=
  (z.1-y.1)/(z.1-x.1) * x.2 + (y.1-x.1)/(z.1-x.1) * z.2

lemma chord_mem {x y z : Point} {S : Set Point}
    (hx : x ∈ S) (hz : z ∈ S) (hl : x.1 < y.1) (hr : y.1 < z.1) :
    (y.1, height x y z) ∈ convexHull ℝ S := by
  have hp : 0 < z.1-x.1 := by linarith
  have h := convex_convexHull ℝ S (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hz)
    (div_nonneg (sub_nonneg.mpr hr.le) hp.le)
    (div_nonneg (sub_nonneg.mpr hl.le) hp.le) (by field_simp; ring)
  convert h using 1
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · rfl

lemma vertical_mem {a b : ℝ} {y : Point} {S : Set Point}
    (ha : (y.1,a) ∈ convexHull ℝ S) (hb : (y.1,b) ∈ convexHull ℝ S)
    (hl : a < y.2) (hr : y.2 < b) : y ∈ convexHull ℝ S := by
  have hp : 0 < b-a := by linarith
  have h := convex_convexHull ℝ S ha hb
    (div_nonneg (sub_nonneg.mpr hr.le) hp.le)
    (div_nonneg (sub_nonneg.mpr hl.le) hp.le) (by field_simp; ring)
  convert h using 1
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> ring

lemma height_signs {x y z : Point} (hl : x.1 < y.1) (hr : y.1 < z.1) :
    (slope x y < slope y z → y.2 < height x y z) ∧
    (slope y z < slope x y → height x y z < y.2) := by
  have hp : 0 < z.1-x.1 := by linarith
  have hu : 0 < y.1-x.1 := by linarith
  have hv : 0 < z.1-y.1 := by linarith
  unfold slope height
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

variable {α : Type}

def Turns (p : α → Point) (b : Bool) (x y z : α) : Prop :=
  if b then slope (p x) (p y) < slope (p y) (p z)
  else slope (p y) (p z) < slope (p x) (p y)

def IsChain (p : α → Point) (b : Bool) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    (p x).1 < (p y).1 → (p y).1 < (p z).1 → Turns p b x y z

def GoodAt (p : α → Point) (s : Finset α) (b : Bool) (y : α) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, (p x).1 < (p y).1 → (p y).1 < (p z).1 → Turns p b x y z

lemma dichotomy {p : α → Point} {s : Finset α} (g : General (Set.range p))
    (h : Extreme (p '' (s : Set α))) {y : α} (hy : y ∈ s) :
    GoodAt p s true y ∨ GoodAt p s false y := by
  by_contra! hbad
  obtain ⟨hl, hr⟩ := hbad
  unfold GoodAt at hl hr
  push Not at hl hr
  obtain ⟨a, ha, b, hb, hal, hbr, hl⟩ := hl
  obtain ⟨c, hc, d, hd, hcl, hdr, hr⟩ := hr
  have n₁ := g.2 _ ⟨a, rfl⟩ _ ⟨y,rfl⟩ _ ⟨b,rfl⟩ hal hbr
  have n₂ := g.2 _ ⟨c, rfl⟩ _ ⟨y,rfl⟩ _ ⟨d,rfl⟩ hcl hdr
  have hx := (height_signs hal hbr).2
    (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm n₁))
  have hz := (height_signs hcl hdr).1 (lt_of_le_of_ne (le_of_not_gt hr) n₂)
  apply h _ ⟨y,hy,rfl⟩
  apply vertical_mem _ _ hx hz
  · exact chord_mem ⟨⟨a,ha,rfl⟩, fun e => hal.ne (congrArg Prod.fst e)⟩
      ⟨⟨b,hb,rfl⟩, fun e => hbr.ne (congrArg Prod.fst e.symm)⟩ hal hbr
  · exact chord_mem ⟨⟨c,hc,rfl⟩, fun e => hcl.ne (congrArg Prod.fst e)⟩
      ⟨⟨d,hd,rfl⟩, fun e => hdr.ne (congrArg Prod.fst e.symm)⟩ hcl hdr

lemma cover [DecidableEq α] {p : α → Point} {s : Finset α} (g : General (Set.range p))
    (h : Extreme (p '' (s : Set α))) :
    ∃ a b : Finset α, IsChain p true a ∧ IsChain p false b ∧ s = a ∪ b := by
  classical
  have aux (o : Bool) : IsChain p o (s.filter (GoodAt p s o)) := by
    intro x hx y hy z hz
    exact (mem_filter.mp hy).2 x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
  refine ⟨_, _, aux true, aux false, ?_⟩
  ext x
  simp only [mem_union, mem_filter]
  exact ⟨fun hx => (dichotomy g h hx).imp (And.intro hx) (And.intro hx),
    fun he => he.elim And.left And.left⟩

end
end LowerHalf
