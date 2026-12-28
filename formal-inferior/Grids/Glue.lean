module
public import Grids.Panels

@[expose] public section
/-! Place the selected panels along a decreasing diagonal. -/
noncomputable section
namespace Mesh838
open Finset
open scoped Classical

variable {ι J : Type*} [Fintype ι] [LinearOrder J] [Fintype J]

def glue (R : ι → ι → J) (X : ι → ℝ) (F : ι → ι → ℝ)
    (d : ι → ι → ℝ) (a c : J → ℝ) (B : J → Bool) (i : ι) : Test :=
  fun x y ↦ ∃ r, B r = true ∧
    Panel X F (wt X r R d) i (x-left a r) (y-above c r)

omit [Fintype ι] in
theorem glue_lower {R : ι → ι → J} {X : ι → ℝ} {F : ι → ι → ℝ}
    {d : ι → ι → ℝ} {a c : J → ℝ} {B : J → Bool} (i : ι) :
    Lower (glue R X F d a c B i) := by
  rintro x y u v hx hy ⟨r, hr, h⟩
  exact ⟨r, hr, panel_lower (W:=wt X r R d) (X:=X) (F:=F) i (u:=u-left a r) (v:=v-above c r)
    (by linarith only [hx]) (by linarith only [hy]) h⟩

section
variable {R : ι → ι → J} {X : ι → ℝ} {F : ι → ι → ℝ}
  {d : ι → ι → ℝ} {a c : J → ℝ} {B : J → Bool}
  (hi : Function.Injective X) (hb : Between X F) (hrb : Between X (revF F))
  (hd : ∀ u v, X u < X v → 0 ≤ d u v)
  (ha : ∀ r, 0 ≤ a r) (hc : ∀ r, 0 ≤ c r)
  (hu : ∀ r, B r = true → ∀ S, Descending X F S → wt X r R d S ≤ a r)
  (hv : ∀ r, B r = true → ∀ S, Descending X (revF F) S → wt X r R d S ≤ c r)

include hi hb hrb hd ha hc hu hv in
theorem rectangle {i j : ι} (hij : X i < X j) (hB : B (R i j) = true) :
    ∃ z t, 0 ≤ z ∧ z + d i j ≤ ∑ r, a r ∧ 0 ≤ t ∧ t + d i j ≤ ∑ r, c r ∧
      ∀ x y, z < x → x < z + d i j → t < y → y < t + d i j →
        ¬(glue R X F d a c B i x y ↔ glue R X F d a c B j x y) := by
  let r := R i j
  obtain ⟨z,t,hz,ht,hj,hno⟩ := panel_gap (R:=R) hi hb hrb hd hij (r:=r) rfl
  have hjb := panel_bound (hu r hB) (hv r hB) hj
  refine ⟨left a r + z, above c r + t, add_nonneg (left_nonneg ha r) hz, ?_,
    add_nonneg (above_nonneg hc r) ht, ?_, ?_⟩
  · linarith only [hjb.1, above_nonneg ha r, split_sum a r]
  · linarith only [hjb.2, left_nonneg hc r, split_sum c r]
  intro x y hx hx' hy hy' eq
  have hg : glue R X F d a c B j x y := by
    refine ⟨r, hB, ?_⟩
    exact panel_lower (W:=wt X r R d) (X:=X) (F:=F) j (u:=z+d i j) (v:=t+d i j)
      (by linarith only [hx']) (by linarith only [hy']) hj
  obtain ⟨s,hs,hh⟩ := eq.mpr hg
  have hhs := panel_bound (hu s hs) (hv s hs) hh
  rcases lt_trichotomy s r with h|h|h
  · linarith only [hx, hz, hhs.1, left_step ha h]
  · subst s; exact hno _ _ (by linarith only [hx]) (by linarith only [hy]) hh
  · linarith only [hy, ht, hhs.2, above_step hc h]

include hi hb hrb hd ha hc hu hv in
theorem glued_separation {s : Finset ι} (hsym : ∀ i j, d i j = d j i)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B (R i j) = true) :
    Separated s d (glue R X F d a c B) (∑ r, a r) (∑ r, c r) := by
  intro i hmi j hmj he
  rcases lt_or_gt_of_ne (show X i ≠ X j from fun h ↦ he (hi h)) with h|h
  · exact rectangle hi hb hrb hd ha hc hu hv h (hB i hmi j hmj he)
  · obtain ⟨z,t,hz,hz',ht,ht',hg⟩ :=
      rectangle hi hb hrb hd ha hc hu hv h (hB j hmj i hmi he.symm)
    rw [hsym i j]
    refine ⟨z,t,hz,hz',ht,ht',?_⟩
    exact fun x y hx hx' hy hy' heq ↦ hg x y hx hx' hy hy' heq.symm

include hi hb hrb hd ha hc hu hv in
theorem selected_entropy {s : Finset ι} (hsym : ∀ i j, d i j = d j i)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B (R i j) = true)
    {p w b u δ : ℝ} (hbu : Budget s d p w)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hmin : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ d i j)
    (hn : (2:ℝ)^b ≤ (s.card:ℝ)) (hu' : 0 < u) :
    (b-4-w-53/63*p*u)*u ≤ ∑ r, (a r + c r) := by
  have hs := glued_separation hi hb hrb hd ha hc hu hv hsym hB
  have h := entropy_grid hs hbu glue_lower (sum_nonneg fun r _ ↦ ha r)
    (sum_nonneg fun r _ ↦ hc r) hu' hp hw hδ hmin hn
  rw [sum_add_distrib]
  exact (le_div_iff₀ hu').mp h

end
end Mesh838
