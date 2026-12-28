module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite entropy bounds via logarithms of fibre sizes. -/
noncomputable section
namespace Mesh838
open Finset Real
open scoped Classical

variable {ι α β γ : Type*}

def fibre (s : Finset ι) (f : ι → α) (x : ι) : Finset ι :=
  s.filter (fun y ↦ f y = f x)

def mass (s : Finset ι) (f : ι → α) (x : ι) : ℝ :=
  (fibre s f x).card

def score (s : Finset ι) (f : ι → α) : ℝ :=
  ∑ x ∈ s, logb 2 (mass s f x)

theorem mem_fibre {s : Finset ι} {f : ι → α} {x y : ι} :
    y ∈ fibre s f x ↔ y ∈ s ∧ f y = f x := mem_filter

theorem mass_pos {s : Finset ι} {x : ι} (hx : x ∈ s) (f : ι → α) :
    0 < mass s f x := by
  have hp := card_pos.mpr (show (fibre s f x).Nonempty from ⟨x, mem_fibre.mpr ⟨hx, rfl⟩⟩)
  exact Nat.cast_pos.mpr hp

theorem score_mono {s : Finset ι} {f : ι → α} {g : ι → β}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    score s f ≤ score s g := by
  refine sum_le_sum fun x hx ↦ logb_le_logb_of_le (by norm_num) (mass_pos hx f) ?_
  apply Nat.cast_le.mpr
  refine card_le_card fun y hy ↦ ?_
  obtain ⟨hy, hxy⟩ := mem_fibre.mp hy
  exact mem_fibre.mpr ⟨hy, h y hy x hx hxy⟩

theorem mean_log {s : Finset ι} (v : ι → ℝ) (hv : ∀ x ∈ s, 0 < v x)
    {k : ℝ} (hk : 0 < k) (hm : ∑ x ∈ s, v x ≤ (s.card : ℝ) * k) :
    ∑ x ∈ s, logb 2 (v x) ≤ (s.card : ℝ) * logb 2 k := by
  have h : ∑ x ∈ s, (log (v x) - log k) ≤ ∑ x ∈ s, (v x / k - 1) := by
    refine sum_le_sum fun x hx ↦ ?_
    rw [← log_div (hv x hx).ne' hk.ne']
    exact log_le_sub_one_of_pos (div_pos (hv x hx) hk)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← sum_div, mul_one] at h
  have hh : ∑ x ∈ s, log (v x) ≤ (s.card : ℝ) * log k := by
    linarith [(div_le_iff₀ hk).mpr hm]
  simp only [logb, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (log_nonneg (by norm_num))


/-- The reciprocal weights of any one fibre add up to one. -/
theorem inverse_fibre (s : Finset ι) (f : ι → α) (a : α) :
    ∑ x ∈ s, (if f x = a then 1 / mass s f x else 0) ≤ (1 : ℝ) := by
  rw [← sum_filter]
  let t := s.filter (fun x ↦ f x = a)
  have he : ∑ x ∈ t, 1 / mass s f x = ∑ _x ∈ t, 1 / (t.card : ℝ) := by
    refine sum_congr rfl fun x hx ↦ ?_
    have hfx := (mem_filter.mp hx).2
    simp only [mass, fibre, hfx, t]
  change ∑ x ∈ t, 1 / mass s f x ≤ (1 : ℝ)
  rw [he, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  by_cases ht : t.card = 0
  · simp [ht]
  · rw [div_self (Nat.cast_ne_zero.mpr ht)]

/-- The cost of the number of possible outcomes of a projection. -/
theorem score_lower {s : Finset ι} (hs : s.Nonempty) (f : ι → α)
    {b a : ℝ} (hb : (2 : ℝ)^b ≤ (s.card : ℝ))
    (ha : ((s.image f).card : ℝ) ≤ (2 : ℝ)^a) :
    (s.card : ℝ) * (b - a) ≤ score s f := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h : ∑ x ∈ s, 1 / mass s f x ≤ (2 : ℝ)^a := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s.image f, (if f x = y then 1 / mass s f x else 0) := by
        refine sum_congr rfl fun x hx ↦ ?_
        simp [mem_image_of_mem f hx]
      _ ≤ _ := by
        rw [sum_comm]
        exact (sum_le_sum (fun y (_ : y ∈ s.image f) ↦ inverse_fibre s f y)).trans
          (by simpa using ha)
  have hh := mean_log (s := s) (fun x ↦ 1 / mass s f x)
    (fun x hx ↦ one_div_pos.mpr (mass_pos hx f))
    (k := (2 : ℝ)^a / (s.card : ℝ)) (by positivity)
    (by rw [mul_div_cancel₀ _ hn.ne']; exact h)
  have he : ∑ x ∈ s, logb 2 (1 / mass s f x) = -score s f := by
    unfold score
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [logb_div (by norm_num) (mass_pos hx f).ne']
    simp
  rw [he, logb_div (by positivity) hn.ne', logb_rpow (by norm_num) (by norm_num)] at hh
  have hl := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hn).mpr hb
  linarith [mul_le_mul_of_nonneg_left hl hn.le]

def corner (s : Finset ι) (f : ι → α) (g : ι → β) (y : ι) : Finset ι :=
  s.filter (fun z ↦ ∃ x ∈ s, f x = f y ∧ g x = g z)

theorem corner_bound {s : Finset ι} (f : ι → α) (g : ι → β) (y : ι) :
    ∑ x ∈ s, (if f x = f y then mass s g x / mass s (fun t ↦ (f t, g t)) x else 0)
     ≤ ((corner s f g y).card : ℝ) := by
  let c := fun x ↦ (f x, g x)
  let a := fun x z ↦ if c x = (f y, g z) then 1 / mass s c x else 0
  calc
    _ = ∑ x ∈ s, ∑ z ∈ s, a x z := by
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : f x = f y
      · simp only [a, c, Prod.mk.injEq, hx, true_and, ↓reduceIte]
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        simp only [mass, fibre, eq_comm]
      · simp only [a, c, Prod.mk.injEq, hx, false_and, ↓reduceIte, sum_const_zero]
    _ = ∑ z ∈ s, ∑ x ∈ s, a x z := sum_comm
    _ ≤ ∑ z ∈ s, if (∃ x ∈ s, f x = f y ∧ g x = g z) then (1:ℝ) else 0 := by
      refine sum_le_sum fun z _ ↦ ?_
      split
      · refine le_trans ?_ (inverse_fibre s c (f y, g z))
        refine sum_le_sum fun x _ ↦ ?_
        by_cases hx : c x = (f y, g z) <;> simp [a, hx]
      next h =>
        refine le_of_eq (sum_eq_zero fun x hx ↦ ?_)
        unfold a
        split
        next he => exact False.elim (h ⟨x, hx, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩)
        · rfl
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl

theorem score_combine {s : Finset ι} (f : ι → α) (g : ι → β)
    {b : ℝ} (hB : ∀ y ∈ s, ((corner s f g y).card : ℝ) ≤ (2:ℝ)^b) :
    score s f + score s g ≤ score s (fun x ↦ (f x, g x)) + (s.card:ℝ)*b := by
  let c := fun x ↦ (f x, g x)
  let v := fun x ↦ mass s f x * (mass s g x / mass s c x)
  have hm : ∑ x ∈ s, v x ≤ (s.card:ℝ) * (2:ℝ)^b := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s,
          if f x = f y then mass s g x / mass s c x else 0 := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have he : (s.filter fun y ↦ f x = f y) = fibre s f x := by
          ext y; simp only [mem_filter, mem_fibre, eq_comm]
        rw [he]; rfl
      _ ≤ _ := by
        rw [sum_comm]
        exact (sum_le_sum (fun y hy ↦ (corner_bound (s:=s) f g y).trans (hB y hy))).trans
          (by rw [sum_const, nsmul_eq_mul])
  have hi := mean_log (s:=s) v
    (fun x hx ↦ mul_pos (mass_pos hx f) (div_pos (mass_pos hx g) (mass_pos hx c)))
    (by positivity) hm
  have he : ∑ x ∈ s, logb 2 (v x) = score s f + score s g - score s c := by
    unfold score
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    dsimp only [v]
    rw [logb_mul (mass_pos hx f).ne' (div_pos (mass_pos hx g) (mass_pos hx c)).ne',
        logb_div (mass_pos hx g).ne' (mass_pos hx c).ne']
    ring
  rw [he, logb_rpow (by norm_num) (by norm_num)] at hi
  exact sub_le_iff_le_add'.mp hi

end Mesh838
