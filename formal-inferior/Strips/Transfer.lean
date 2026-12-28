module
public import Grids.Fibres
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Column recurrence for the number of monotone paths between two barriers.
Rows are numbered from 1. An ordinate is the number of rows omitted at the
top of a column and can thus be zero as well. -/

noncomputable section
namespace Mesh838.Corridor
open Finset Real

structure Walls where
  l : ℕ → ℕ
  u : ℕ → ℕ
  left : Monotone l
  right : Monotone u
  fit : ∀ i, l i ≤ u i
  start : l 0 = 0

def step (P : ℕ → ℝ) (l u y : ℕ) := ∑ i ∈ Icc l (min y u), P i

variable {P Q : ℕ → ℝ}

theorem step_mono (h : ∀ i, 0 ≤ P i) (l u : ℕ) : Monotone (step P l u) :=
  fun _ _ hle ↦ sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl (min_le_min_right _ hle)) (fun i _ _ ↦ h i)

theorem step_pos {l u y : ℕ} (h : ∀ i, l ≤ i → 0 < P i)
    (hl : l ≤ u) (hy : l ≤ y) : 0 < step P l u y := by
  refine sum_pos (fun i hi ↦ h _ (mem_Icc.mp hi).1) ⟨l,mem_Icc.mpr ⟨le_rfl,?_⟩⟩
  exact le_min hy hl

/-- Prefix sums preserve the decreasing likelihood ratio. The earlier vector
can have extra mass to the left of the common interval. -/
theorem prefix_ratio {a b x y : ℕ} (h : a ≤ b) (hx : b ≤ x) (hxy : x ≤ y)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hr : ∀ i j, b ≤ i → i ≤ j → P j * Q i ≤ P i * Q j) :
    (∑ i ∈ Icc a y, P i) * (∑ j ∈ Icc b x, Q j) ≤
      (∑ i ∈ Icc a x, P i) * (∑ j ∈ Icc b y, Q j) := by
  have split (p : ℕ → ℝ) (c : ℕ) (hc : c ≤ x) :
      ∑ i ∈ Icc c y, p i = (∑ i ∈ Icc c x, p i) + ∑ i ∈ Ioc x y, p i := by
    have hu : Icc c y = Icc c x ∪ Ioc x y := by
      ext z
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    rw [hu,sum_union (by
      rw [disjoint_left]
      simp only [mem_Icc,mem_Ioc]
      omega)]
  rw [split P a (h.trans hx),split Q b hx,add_mul,mul_add,add_le_add_iff_left]
  calc
    _ ≤ (∑ i ∈ Icc b x, P i) * ∑ j ∈ Ioc x y, Q j := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i hi ↦ ?_
      rw [sum_mul, mul_sum]
      exact sum_le_sum fun j hj ↦ hr _ _ (mem_Icc.mp hi).1
        ((mem_Icc.mp hi).2.trans (mem_Ioc.mp hj).1.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc h le_rfl) fun i _ _ ↦ hp i)
      (sum_nonneg fun i _ ↦ hq i)

theorem step_ratio {a b u v x y : ℕ} (h : a ≤ b) (hu : u ≤ v)
    (hx : b ≤ x) (hxy : x ≤ y) (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hr : ∀ i j, b ≤ i → i ≤ j → P j * Q i ≤ P i * Q j) :
    step P a u y * step Q b v x ≤ step P a u x * step Q b v y := by
  by_cases he : u ≤ x
  · have e : step P a u y = step P a u x := by
      simp only [step,min_eq_right he,min_eq_right (he.trans hxy)]
    rw [e]
    exact mul_le_mul_of_nonneg_left (step_mono hq b v hxy)
      (sum_nonneg fun i _ ↦ hp i)
  have ex : x ≤ u := (not_le.mp he).le
  have eh : x ≤ min y u := le_min hxy ex
  calc
    _ ≤ step P a u x * step Q b v (min y u) := by
      simp only [step,min_eq_left ex,min_eq_left (ex.trans hu),
        min_eq_left ((min_le_right y u).trans hu)]
      exact prefix_ratio h hx eh hp hq hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (step_mono hq b v (min_le_left y u))
      (sum_nonneg fun i _ ↦ hp i)

namespace Walls
variable (W : Walls)

def value (s x : ℕ) : ℕ → ℝ :=
  if _h : x = 0 ∨ s = 0 then fun _ ↦ 1
  else step (value s (x-s)) (W.l x) (W.u x)
termination_by x
decreasing_by omega

@[simp] theorem value_zero (s : ℕ) : W.value s 0 = fun _ ↦ 1 := by rw [value, dite_eq_left (Or.inl rfl)]

theorem value_succ {s x : ℕ} (hs : 0 < s) (hx : 0 < x) :
    W.value s x = step (W.value s (x-s)) (W.l x) (W.u x) := by
  rw [value, dite_eq_right (by omega)]

theorem value_nn {s : ℕ} (hs : 0 < s) (x y : ℕ) : 0 ≤ W.value s x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · simp
    rw [W.value_succ hs hx]
    exact sum_nonneg fun i _ ↦ ih _ (by omega : x-s < x) i

theorem value_pos {s : ℕ} (hs : 0 < s) (x y : ℕ) (hy : W.l x ≤ y) :
    0 < W.value s x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · simp
    rw [W.value_succ hs hx]
    exact step_pos (fun i hi ↦ ih _ (by omega : x-s < x) i
      ((W.left (Nat.sub_le x s)).trans hi)) (W.fit x) hy

theorem value_mono {s : ℕ} (hs : 0 < s) (x : ℕ) : Monotone (W.value s x) := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · rw [value_zero]
    exact monotone_const
  rw [W.value_succ hs hx]
  exact step_mono (W.value_nn hs (x-s)) _ _

theorem value_flat {s x y z : ℕ} (hs : 0 < s) (hy : W.u x ≤ y) (hz : W.u x ≤ z) :
    W.value s x y = W.value s x z := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp
  rw [W.value_succ hs hx]
  simp only [step,min_eq_right hy,min_eq_right hz]

theorem ratio {a b : ℕ} (hb : 0 < b) (hh : b ≤ a)
    (j i : ℕ) (hij : i ≤ j) (x y : ℕ) (hx : W.l j ≤ x) (hxy : x ≤ y) :
    W.value a i y * W.value b j x ≤ W.value a i x * W.value b j y := by
  induction j using Nat.strong_induction_on generalizing i x y with
  | h j ih =>
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · simpa using W.value_mono hb j hxy
    have hj : 0 < j := hi.trans_le hij
    have ha := hb.trans_le hh
    rw [W.value_succ ha hi,W.value_succ hb hj]
    apply step_ratio (W.left hij) (W.right hij) hx hxy
      (W.value_nn ha _) (W.value_nn hb _)
    intro l u hl hu
    exact ih _ (by omega : j-b<j) (i-a) (by omega) l u
      ((W.left (Nat.sub_le j b)).trans hl) hu

def count (s x : ℕ) := W.value s x (W.u x)

theorem count_pos {s : ℕ} (hs : 0 < s) (x : ℕ) : 0 < W.count s x :=
  W.value_pos hs x _ (W.fit x)

theorem count_eq {s x : ℕ} (hs : 0 < s) (hx : 0 < x) :
    W.count s x = ∑ i ∈ Icc (W.l x) (W.u x), W.value s (x-s) i := by
  rw [count,W.value_succ hs hx,step,min_self]

theorem count_mul {a b : ℕ} (hb : 0 < b) (hh : b ≤ a) (x : ℕ) :
    W.count b x * W.count a (x-a) ≤ W.count a x * W.count b (x-b) := by
  have ha := hb.trans_le hh
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp [count]
  rw [W.count_eq hb hx,W.count_eq ha hx, sum_mul,sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_Icc.mp hi
  rw [count,count,W.value_flat ha le_rfl (W.right (Nat.sub_le x a)),
    W.value_flat hb le_rfl (W.right (Nat.sub_le x b)),mul_comm (W.value b _ i)]
  exact W.ratio hb hh (x-b) (x-a) (by omega) i (W.u x)
    ((W.left (Nat.sub_le x b)).trans hi'.1) hi'.2

theorem increment {a b : ℕ} (hb : 0 < b) (hh : b ≤ a) (x : ℕ) :
    logb 2 (W.count b x) - logb 2 (W.count b (x-b)) ≤
      logb 2 (W.count a x) - logb 2 (W.count a (x-a)) := by
  have ha := hb.trans_le hh
  have h := logb_le_logb_of_le (b := 2) (by norm_num)
    (mul_pos (W.count_pos hb x) (W.count_pos ha (x-a))) (W.count_mul hb hh x)
  rw [logb_mul (W.count_pos hb _).ne' (W.count_pos ha _).ne',
    logb_mul (W.count_pos ha _).ne' (W.count_pos hb _).ne'] at h
  linarith
end Walls

end Mesh838.Corridor
