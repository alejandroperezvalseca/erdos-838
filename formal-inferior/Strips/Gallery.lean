module
public import Strips.Masks

@[expose] public section
/-! Projecting a corridor to the Cartesian product of two arithmetic progressions. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {s t x y : ℕ}

def Region.gallery (R : Region) (s x t y : ℕ) : Finset Pattern :=
  let W := R.walls (axis t y)
  (W.words s x (W.u x)).image (paint (axis s x) (axis t y))

variable (R : Region)

theorem Region.mem_gallery (hs : 0 < s) (x t y : ℕ) (p : Pattern) :
    p ∈ R.gallery s x t y ↔ Fits R (axis s x) (axis t y) p := by
  let W := R.walls (axis t y)
  change p ∈ (W.words s x (W.u x)).image _ ↔ _
  constructor
  · intro hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact fits_paint ((W.mem_words hs _ _ _).mp hv) fun _ hi ↦ (mem_axis.mp hi).1.ne'
  · intro h
    exact mem_image.mpr ⟨_,(W.mem_words hs _ _ _).mpr
      (h.good (W.u x) (fun _ hi ↦ W.right (axis_le hi))), h.restore⟩

theorem Region.card_gallery (hs : 0 < s) (x t y : ℕ) :
    ((R.gallery s x t y).card : ℝ) = (R.walls (axis t y)).count s x := by
  let W := R.walls (axis t y)
  change (((W.words s x (W.u x)).image _).card : ℝ) = W.value s x (W.u x)
  rw [card_image_of_injOn, W.words_card hs]
  intro f hf g hg he
  exact paint_inj R _ _ _ ((W.mem_words hs _ _ _).mp hf) ((W.mem_words hs _ _ _).mp hg) he

theorem Region.gallery_pos (hs : 0 < s) (x t y : ℕ) :
    0 < ((R.gallery s x t y).card : ℝ) := by
  rw [R.card_gallery hs]
  exact Walls.count_pos _ hs _

theorem flip_inj : Function.Injective flip := fun a b he ↦ by
  exact congrArg flip he

theorem Region.card_trans (hs : 0 < s) (ht : 0 < t) (x y : ℕ) :
    (R.gallery s x t y).card = (R.trans.gallery t y s x).card := by
  have he : (R.gallery s x t y).image flip = R.trans.gallery t y s x := by
    ext p
    rw [mem_image, R.trans.mem_gallery ht]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ((R.mem_gallery hs _ _ _ _).mp hq).trans
    · intro h
      exact ⟨flip p,(R.mem_gallery hs _ _ _ _).mpr h.trans,rfl⟩
  rw [← he, card_image_of_injective _ flip_inj]

theorem axis_card (hs : 0 < s) (hx : 0 < x) :
    (axis s x).card = (axis s (x-s)).card + 1 := by
  rw [axis_recur hs hx, card_insert_of_notMem]
  exact fun h ↦ (axis_prev_lt hs hx h).false

theorem sum_pow_two (a y : ℕ) :
    ∑ i ∈ range (y+1), (2:ℝ)^(a+i) ≤ 2^(a+y+1) := by
  induction y with
  | zero => simp [pow_succ]
  | succ y ih =>
    rw [sum_range_succ,← Nat.add_assoc,pow_succ _ (a+y+1)]
    linarith

theorem Walls.value_bound (W : Walls) (hs : 0 < s) (x y : ℕ) :
    W.value s x y ≤ (2:ℝ)^((axis s x).card + y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · rw [W.value_zero]
      exact one_le_pow₀ (by norm_num)
    rw [W.value_succ hs hx,step,axis_card hs hx, Nat.add_right_comm]
    refine le_trans (sum_le_sum (fun i _ ↦ ih (x-s) (by omega) i)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
      (sum_pow_two _ y)
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((mem_Icc.mp hi).2.trans (min_le_left _ _)))

theorem Region.gallery_bound (hs : 0 < s) (x t y : ℕ) :
    ((R.gallery s x t y).card : ℝ) ≤ (2:ℝ)^((axis s x).card + (axis t y).card) := by
  rw [R.card_gallery hs, Walls.count]
  refine le_trans (Walls.value_bound _ hs _ _) (pow_le_pow_right₀ (by norm_num) ?_)
  exact Nat.add_le_add_left (ht_le (axis t y) R.lo x) _

end Mesh838.Corridor
