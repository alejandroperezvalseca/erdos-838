module
public import Scale.Vertical

/-! The horizontal support of a polygon remains in convex position. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

def base (S : Finset Label) : Finset Point := S.image Prod.fst

theorem mem_base {S : Finset Label} {x : Point} :
    x ∈ base S ↔ ∃ i : Bool, (x,i) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨y,i⟩,hi,e⟩ := mem_image.mp h
    change y = x at e
    subst y
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact mem_image.mpr ⟨(x,i),hi,rfl⟩

theorem base_subset {S : Finset Label} {P : Finset Point} (h : S ⊆ pairs P) :
    base S ⊆ P := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_base.mp hx
  exact mem_pairs.mp (h hi)

lemma area_lt {x y z : Point} (hl : x.1 < y.1) (hr : y.1 < z.1) :
    area x y z < 0 ↔ slope x y < slope y z := by
  rw [area, sub_neg, slope, slope, div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)]

lemma area_gt {x y z : Point} (hl : x.1 < y.1) (hr : y.1 < z.1) :
    0 < area x y z ↔ slope y z < slope x y := by
  rw [area, sub_pos, slope, slope, div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr hl)]

lemma chord {S : Finset Label} {x y z : Point} {i j k : Bool} (d : ℝ)
    (hx : (x,i) ∈ S) (hz : (z,k) ∈ S)
    (hl : x.1 < y.1) (hr : y.1 < z.1) :
    (y.1,height (lift d x i) (lift d y j) (lift d z k)) ∈
      convexHull ℝ ((S.image (copies d) : Set Point) \ {lift d y j}) := by
  apply chord_mem (x := lift d x i) (y := lift d y j) (z := lift d z k)
    _ _ hl hr
  · exact ⟨mem_image.mpr ⟨(x,i),hx,rfl⟩, fun h ↦ hl.ne (by have a := congrArg Prod.fst (show lift d x i = lift d y j from h); exact a)⟩
  · exact ⟨mem_image.mpr ⟨(z,k),hz,rfl⟩, fun h ↦ hr.ne' (by have a := congrArg Prod.fst (show lift d z k = lift d y j from h); exact a)⟩

theorem base_extreme {S : Finset Label} {P : Finset Point} {d : ℝ}
    (hn : NoThree (P : Set Point)) (hf : Set.InjOn Prod.fst (P : Set Point))
    (hs : Stable P d) (h : S ⊆ pairs P)
    (he : Extreme (S.image (copies d) : Set Point)) : Extreme (base S : Set Point) := by
  intro y hy hc
  have sub := base_subset h
  have hno : NoThree (base S : Set Point) :=
    fun p hp q hq r hr ↦ hn p (sub hp) q (sub hq) r (sub hr)
  have mono : Set.InjOn Prod.fst (base S : Set Point) := hf.mono sub
  obtain ⟨x,hx,z,hz,hl,hr,hu⟩ := witness hno mono hy hc (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨v,hv,w,hw,hv',hw',hb⟩ := witness hno mono hy hc (by norm_num : (-1:ℝ) ≠ 0)
  simp only [one_mul] at hu
  simp only [neg_one_mul, neg_lt_neg_iff] at hb
  obtain ⟨j,hj⟩ := mem_base.mp hy
  obtain ⟨i,hi⟩ := mem_base.mp hx
  obtain ⟨k,hk⟩ := mem_base.mp hz
  obtain ⟨a,ha⟩ := mem_base.mp hv
  obtain ⟨b,hb'⟩ := mem_base.mp hw
  have huu := (hs x (sub hx) y (sub hy) z (sub hz) i j k).1 ((area_lt hl hr).mpr hu)
  have hbb := (hs v (sub hv) y (sub hy) w (sub hw) a j b).2 ((area_gt hv' hw').mpr hb)
  have htop : (lift d y j).2 < height (lift d x i) (lift d y j) (lift d z k) :=
    (height_signs (x := lift d x i) (y := lift d y j) (z := lift d z k) hl hr).1
      ((area_lt (x := lift d x i) (y := lift d y j) (z := lift d z k) hl hr).mp huu)
  have hbot : height (lift d v a) (lift d y j) (lift d w b) < (lift d y j).2 :=
    (height_signs (x := lift d v a) (y := lift d y j) (z := lift d w b) hv' hw').2
      ((area_gt (x := lift d v a) (y := lift d y j) (z := lift d w b) hv' hw').mp hbb)
  apply he (lift d y j) (mem_image.mpr ⟨(y,j),hj,rfl⟩)
  exact vertical_mem (y := lift d y j) (chord (j := j) d ha hb' hv' hw')
    (chord (j := j) d hi hk hl hr) hbot htop

def doubled (S : Finset Label) : Finset Point :=
  (base S).filter fun y ↦ (y,false) ∈ S ∧ (y,true) ∈ S

lemma no_middle {S : Finset Label} {P : Finset Point} {d : ℝ}
    (hn : NoThree (P : Set Point)) (hd : 0 < d) (hs : Stable P d)
    (h : S ⊆ pairs P) (he : Extreme (S.image (copies d) : Set Point))
    {x y z : Point} (hx : x ∈ base S) (hy : y ∈ doubled S) (hz : z ∈ base S)
    (hl : x.1 < y.1) (hr : y.1 < z.1) : False := by
  obtain ⟨hy,h0,h1⟩ := mem_filter.mp hy
  obtain ⟨i,hi⟩ := mem_base.mp hx
  obtain ⟨k,hk⟩ := mem_base.mp hz
  have sub := base_subset h
  have hne := slopes_differ hn (sub hx) (sub hy) (sub hz) hl hr
  have hlt : (lift d y false).2 < (lift d y true).2 := by simp [lift,hd]
  rcases hne.lt_or_gt with hu | hb
  · have haa := (hs x (sub hx) y (sub hy) z (sub hz) i true k).1 ((area_lt hl hr).mpr hu)
    have htop : (lift d y true).2 < height (lift d x i) (lift d y true) (lift d z k) :=
      (height_signs (x := lift d x i) (y := lift d y true) (z := lift d z k) hl hr).1
        ((area_lt (x := lift d x i) (y := lift d y true) (z := lift d z k) hl hr).mp haa)
    have other : lift d y false ∈ convexHull ℝ ((S.image (copies d) : Set Point) \ {lift d y true}) := by
      refine subset_convexHull ℝ ((S.image (copies d) : Set Point) \ {lift d y true}) ?_
      exact ⟨mem_image.mpr ⟨(y,false),h0,rfl⟩,
        fun e ↦ hlt.ne (by have a := congrArg Prod.snd (show lift d y false = lift d y true from e); exact a)⟩
    apply he (lift d y true) (mem_image.mpr ⟨(y,true),h1,rfl⟩)
    exact vertical_mem (y := lift d y true) other (chord (j := true) d hi hk hl hr) hlt htop
  · have haa := (hs x (sub hx) y (sub hy) z (sub hz) i false k).2 ((area_gt hl hr).mpr hb)
    have hbot : height (lift d x i) (lift d y false) (lift d z k) < (lift d y false).2 :=
      (height_signs (x := lift d x i) (y := lift d y false) (z := lift d z k) hl hr).2
        ((area_gt (x := lift d x i) (y := lift d y false) (z := lift d z k) hl hr).mp haa)
    have other : lift d y true ∈ convexHull ℝ ((S.image (copies d) : Set Point) \ {lift d y false}) := by
      refine subset_convexHull ℝ ((S.image (copies d) : Set Point) \ {lift d y false}) ?_
      exact ⟨mem_image.mpr ⟨(y,true),h1,rfl⟩,
        fun e ↦ hlt.ne' (by have a := congrArg Prod.snd (show lift d y true = lift d y false from e); exact a)⟩
    apply he (lift d y false) (mem_image.mpr ⟨(y,false),h0,rfl⟩)
    exact vertical_mem (y := lift d y false) (chord (j := false) d hi hk hl hr) other hbot hlt

def ends (R : Finset Point) : Finset Point :=
  R.filter fun y ↦ ¬ ∃ x ∈ R, ∃ z ∈ R, x.1 < y.1 ∧ y.1 < z.1

theorem ends_sub (R : Finset Point) : ends R ⊆ R := filter_subset _ _

theorem ends_card {R : Finset Point} (hf : Set.InjOn Prod.fst (R : Set Point)) :
    (ends R).card ≤ 2 := by
  by_cases h : R.Nonempty
  · obtain ⟨x,hx,hmin⟩ := R.exists_min_image Prod.fst h
    obtain ⟨z,hz,hmax⟩ := R.exists_max_image Prod.fst h
    have hsub : ends R ⊆ {x,z} := by
      intro y hy
      obtain ⟨hy,hw⟩ := mem_filter.mp hy
      simp only [mem_insert, mem_singleton]
      by_contra! hne
      exact hw ⟨x,hx,z,hz,lt_of_le_of_ne (hmin y hy)
        (fun e ↦ hne.1 (hf hx hy e).symm),lt_of_le_of_ne (hmax y hy)
        (fun e ↦ hne.2 (hf hy hz e))⟩
    exact (card_le_card hsub).trans (card_le_two)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [ends]

theorem doubled_sub {S : Finset Label} {P : Finset Point} {d : ℝ}
    (hn : NoThree (P : Set Point)) (hd : 0 < d) (hs : Stable P d)
    (h : S ⊆ pairs P) (he : Extreme (S.image (copies d) : Set Point)) :
    doubled S ⊆ ends (base S) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩
  rintro ⟨x,hx,z,hz,hl,hr⟩
  exact no_middle hn hd hs h he hx hy hz hl hr

end LowerHalf.Weighted
