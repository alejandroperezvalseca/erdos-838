module
public import Grids.Chains

@[expose] public section
/-! An explicit decreasing set for each vertex, built from the two
directional ranks in a single band. -/
noncomputable section
namespace Mesh838
open Finset
open scoped Classical

variable {ι J : Type*}

def revF (F : ι → ι → ℝ) (i j : ι) := -F i j

def Panel (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) (i : ι) : Test :=
  fun x y ↦ ∃ (t : ℝ) (S T : Finset ι),
    Ends X F S i t ∧ Ends X (revF F) T i (-t) ∧ x ≤ W S ∧ y ≤ W T

theorem panel_lower {X : ι → ℝ} {F : ι → ι → ℝ} {W : Finset ι → ℝ} (i : ι) :
    Lower (Panel X F W i) := by
  rintro x y u v hx hy ⟨t, S, T, hs, ht, hu, hv⟩
  exact ⟨t, S, T, hs, ht, hx.trans hu, hy.trans hv⟩

theorem panel_bound {X : ι → ℝ} {F : ι → ι → ℝ} {W : Finset ι → ℝ}
    {a c : ℝ} (ha : ∀ S, Descending X F S → W S ≤ a)
    (hc : ∀ S, Descending X (revF F) S → W S ≤ c)
    {i : ι} {x y : ℝ} (h : Panel X F W i x y) : x ≤ a ∧ y ≤ c := by
  obtain ⟨t,S,T,hs,ht,hx,hy⟩ := h
  exact ⟨hx.trans (ha S hs.1), hy.trans (hc T ht.1)⟩

theorem panel_gap [Fintype ι] {X : ι → ℝ} {F : ι → ι → ℝ} {d : ι → ι → ℝ}
    {R : ι → ι → J} {i j : ι} {r : J}
    (hi : Function.Injective X) (hb : Between X F) (hrb : Between X (revF F))
    (hd : ∀ u v, X u < X v → 0 ≤ d u v)
    (hij : X i < X j) (hr : R i j = r) :
    let T := Panel X F (wt X r R d)
    ∃ z t : ℝ, 0 ≤ z ∧ 0 ≤ t ∧ T j (z + d i j) (t + d i j) ∧
      ∀ x y, z < x → t < y → ¬ T i x y := by
  let W := wt X r R d
  obtain ⟨S,hS,hmaxS⟩ := best_ends X F i (F i j) W
  obtain ⟨U,hU,hmaxU⟩ := best_ends X (revF F) i (-F i j) W
  refine ⟨W S, W U, wt_nonneg hd S, wt_nonneg hd U, ?_, ?_⟩
  · exact ⟨F i j, insert j S, insert j U, ends_extend hi hb hij hS,
      ends_extend hi hrb hij hU, wt_extend hd hij hr hS, wt_extend hd hij hr hU⟩
  · rintro x y hx hy ⟨t,S',U',hs,hu,hx',hy'⟩
    rcases le_total (F i j) t with h|h
    · exact hx.not_ge (hx'.trans (hmaxS _ (ends_mono hs h)))
    · exact hy.not_ge (hy'.trans (hmaxU _ (ends_mono hu (neg_le_neg h))))

section

variable [LinearOrder J] [Fintype J]

def left (a : J → ℝ) (r : J) : ℝ := ∑ t, if t < r then a t else 0
def above (a : J → ℝ) (r : J) : ℝ := ∑ t, if r < t then a t else 0

theorem left_nonneg {a : J → ℝ} (ha : ∀ t, 0 ≤ a t) (r : J) : 0 ≤ left a r := by
  refine sum_nonneg fun t _ ↦ ?_
  split
  · exact ha _
  · exact le_rfl

theorem above_nonneg {a : J → ℝ} (ha : ∀ t, 0 ≤ a t) (r : J) : 0 ≤ above a r := by
  refine sum_nonneg fun t _ ↦ ?_
  split
  · exact ha _
  · exact le_rfl

theorem split_sum (a : J → ℝ) (r : J) :
    left a r + a r + above a r = ∑ t, a t := by
  have he : a r = ∑ t, if t = r then a t else 0 := by simp
  unfold left above
  rw [he, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rcases lt_trichotomy t r with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

theorem left_step {a : J → ℝ} (ha : ∀ t, 0 ≤ a t) {i j : J} (h : i < j) :
    left a i + a i ≤ left a j := by
  have he : a i = ∑ t, if t = i then a t else 0 := by simp
  unfold left
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  rcases lt_trichotomy t i with e|e|e
  · simp [e, e.ne, e.trans h]
  · simp [e,h]
  · simp [e.not_gt,e.ne']
    split
    · exact ha _
    · exact le_rfl

theorem above_step {a : J → ℝ} (ha : ∀ t, 0 ≤ a t) {i j : J} (h : i < j) :
    above a j + a j ≤ above a i := by
  have he : a j = ∑ t, if t = j then a t else 0 := by simp
  unfold above
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  rcases lt_trichotomy t j with e|e|e
  · simp [e.not_gt,e.ne]
    split
    · exact ha _
    · exact le_rfl
  · simp [e,h]
  · simp [e, e.ne', h.trans e]

end
end Mesh838
