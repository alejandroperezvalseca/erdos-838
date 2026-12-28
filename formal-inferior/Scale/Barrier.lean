module
public import Scale.Shear

/-! Two strict chords at each interior point. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

lemma separate (L R : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ R, a < b) :
    ∃ c : ℝ, (∀ a ∈ L, a < c) ∧ (∀ b ∈ R, c < b) := by
  by_cases hl : L.Nonempty
  · obtain ⟨a,ha,hm⟩ := L.exists_max_image id hl
    by_cases hr : R.Nonempty
    · obtain ⟨b,hb,hn⟩ := R.exists_min_image id hr
      obtain ⟨c,hac,hcb⟩ := exists_between (h a ha b hb)
      exact ⟨c,fun x hx ↦ lt_of_le_of_lt (hm x hx) hac,
        fun y hy ↦ lt_of_lt_of_le hcb (hn y hy)⟩
    · exact ⟨a+1,fun x hx ↦ lt_of_le_of_lt (hm x hx) (lt_add_one a),
        fun y hy ↦ (hr ⟨y,hy⟩).elim⟩
  · by_cases hr : R.Nonempty
    · obtain ⟨b,_,hn⟩ := R.exists_min_image id hr
      exact ⟨b-1,fun x hx ↦ (hl ⟨x,hx⟩).elim,
        fun y hy ↦ lt_of_lt_of_le (sub_one_lt b) (hn y hy)⟩
    · exact ⟨0,fun x hx ↦ (hl ⟨x,hx⟩).elim, fun y hy ↦ (hr ⟨y,hy⟩).elim⟩

lemma half_plane (p : Point) (o c : ℝ) :
    Convex ℝ {q : Point | o * (q.2-p.2) < c * (q.1-p.1)} := by
  intro x hx y hy a b ha hb he
  simp only [Set.mem_ofPred, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have h : a * (o * (x.2-p.2)) + b * (o * (y.2-p.2)) <
      a * (c * (x.1-p.1)) + b * (c * (y.1-p.1)) := by
    rcases ha.eq_or_lt with hzero | hp
    · have hp : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
        (mul_lt_mul_of_pos_left hy hp)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hp)
        (mul_le_mul_of_nonneg_left hy.le hb)
  linear_combination h + (o*p.2 - c*p.1) * he

lemma slopes_differ {S : Set Point} (hn : NoThree S) {x p z : Point}
    (hx : x ∈ S) (hp : p ∈ S) (hz : z ∈ S) (hl : x.1 < p.1) (hr : p.1 < z.1) :
    slope x p ≠ slope p z := by
  have h := hn x hx p hp z hz (fun h ↦ hl.ne (congrArg Prod.fst h))
    (fun h ↦ hr.ne (congrArg Prod.fst h)) (fun h ↦ (hl.trans hr).ne (congrArg Prod.fst h))
  exact fun e ↦ h ((div_eq_div_iff (sub_ne_zero.mpr hl.ne') (sub_ne_zero.mpr hr.ne')).mp e)

lemma witness {S : Finset Point} (hn : NoThree (S : Set Point))
    (hf : Set.InjOn Prod.fst (S : Set Point)) {p : Point} (hp : p ∈ S)
    (hc : p ∈ convexHull ℝ ((S : Set Point) \ {p}))
    {o : ℝ} (ho : o ≠ 0) :
    ∃ x ∈ S, ∃ z ∈ S, x.1 < p.1 ∧ p.1 < z.1 ∧ o * slope x p < o * slope p z := by
  by_contra! h
  let L := (S.filter fun z ↦ p.1 < z.1).image (fun z ↦ o * slope p z)
  let R := (S.filter fun x ↦ x.1 < p.1).image (fun x ↦ o * slope x p)
  have he : ∀ a ∈ L, ∀ b ∈ R, a < b := by
    intro a ha b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    refine lt_of_le_of_ne (h x hx z hz hl hr) ?_
    exact fun e ↦ slopes_differ hn hx hp hz hl hr (mul_left_cancel₀ ho e.symm)
  obtain ⟨c,hl,hr⟩ := separate L R he
  have sub : (S : Set Point) \ {p} ⊆ {q : Point | o * (q.2-p.2) < c * (q.1-p.1)} := by
    rintro q ⟨hq,hne⟩
    change o * (q.2-p.2) < c * (q.1-p.1)
    rcases lt_or_gt_of_ne (show q.1 ≠ p.1 from fun e ↦ hne (hf hq hp e)) with hq' | hq'
    · have hlt : c < o * slope q p :=
        hr _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hq'⟩,rfl⟩)
      rw [slope, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq')] at hlt
      linarith
    · have hlt : o * slope p q < c :=
        hl _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hq'⟩,rfl⟩)
      rwa [slope, ← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hq')] at hlt
  have hh := convexHull_min sub (half_plane p o c) hc
  change o * (p.2-p.2) < c * (p.1-p.1) at hh
  simp at hh

end LowerHalf.Weighted
