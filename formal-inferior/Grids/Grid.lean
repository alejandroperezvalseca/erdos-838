module
public import Grids.Split
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
/-! A trace of a lower set on an arbitrary finite rectangular grid. -/
noncomputable section
namespace Mesh838
open Finset Real
open scoped Classical

variable {ι α β : Type*}

theorem image_le_of_refines {s : Finset ι} (f : ι → α) (g : ι → β)
    (h : ∀ i ∈ s, ∀ j ∈ s, g i = g j → f i = f j) :
    (s.image f).card ≤ (s.image g).card := by
  rcases s.eq_empty_or_nonempty with hem | ⟨i₀, hi₀⟩
  · simp [hem]
  let φ : β → α := fun b ↦ if hp : ∃ i ∈ s, g i = b then f hp.choose else f i₀
  apply card_le_card_of_surjOn φ
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  refine ⟨g i, mem_image_of_mem g hi, ?_⟩
  have hp : ∃ k ∈ s, g k = g i := ⟨i, hi, rfl⟩
  dsimp [φ]
  rw [dite_eq_left hp]
  exact h _ hp.choose_spec.1 i hi hp.choose_spec.2

abbrev Test := ℝ → ℝ → Prop

def Lower (D : Test) : Prop :=
  ∀ ⦃x y u v : ℝ⦄, x ≤ u → y ≤ v → D u v → D x y

def traceAt (D : ι → Test) (s t : Finset ℝ) (i : ι) : Test :=
  fun x y ↦ x ∈ s ∧ y ∈ t ∧ D i x y

/-- Removing the left column or the top row, depending on the value at the
top left corner, costs at most one bit. -/
theorem trace_bound (D : ι → Test) (hD : ∀ i, Lower (D i))
    (P : Finset ι) (s t : Finset ℝ) :
    (P.image (traceAt D s t)).card ≤ 2 ^ (s.card + t.card) := by
  generalize he : s.card + t.card = n
  induction n using Nat.strong_induction_on generalizing P s t with
  | _ n ih =>
  have hp : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (by positivity)
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    have hu : P.image (traceAt D ∅ t) ⊆ {fun _ _ ↦ False} := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      simp [traceAt, funext_iff]
    exact (card_le_card hu).trans (by simpa using hp)
  rcases t.eq_empty_or_nonempty with ht|ht
  · subst t
    have hu : P.image (traceAt D s ∅) ⊆ {fun _ _ ↦ False} := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      simp [traceAt, funext_iff]
    exact (card_le_card hu).trans (by simpa using hp)
  let a := s.min' hs
  let b := t.max' ht
  have ha : a ∈ s := min'_mem s hs
  have hb : b ∈ t := max'_mem t ht
  have hspos := card_pos.mpr hs
  have htpos := card_pos.mpr ht
  let Q := P.filter (fun i ↦ D i a b)
  let R := P.filter (fun i ↦ ¬ D i a b)
  have hl : (Q.image (traceAt D s t)).card ≤ 2 ^ (n-1) := by
    refine (image_le_of_refines _ (traceAt D (s.erase a) t) ?_).trans
      (ih (n-1) (by omega) Q (s.erase a) t (by rw [card_erase_of_mem ha]; omega))
    intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    funext x y
    by_cases hx : x = a
    · subst x
      by_cases hy : y ∈ t
      · have hyb : y ≤ b := le_max' _ _ hy
        simp [traceAt, hD i le_rfl hyb hi', hD j le_rfl hyb hj']
      · simp [traceAt, hy]
    · have hxy := congrFun (congrFun hij x) y
      simpa only [traceAt, mem_erase, Ne, hx, not_false_eq_true, true_and] using hxy
  have hr : (R.image (traceAt D s t)).card ≤ 2 ^ (n-1) := by
    refine (image_le_of_refines _ (traceAt D s (t.erase b)) ?_).trans
      (ih (n-1) (by omega) R s (t.erase b) (by rw [card_erase_of_mem hb]; omega))
    intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    funext x y
    by_cases hy : y = b
    · subst y
      by_cases hx : x ∈ s
      · have hax : a ≤ x := min'_le _ _ hx
        have hix : ¬ D i x b := fun h ↦ hi' (hD i hax le_rfl h)
        have hjx : ¬ D j x b := fun h ↦ hj' (hD j hax le_rfl h)
        simp [traceAt, hix, hjx]
      · simp [traceAt, hx]
    · have hxy := congrFun (congrFun hij x) y
      simpa only [traceAt, mem_erase, Ne, hy, not_false_eq_true, true_and] using hxy
  have heq : P = Q ∪ R := (filter_union_filter_not_eq _ P).symm
  rw [heq, image_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add hl hr).trans ?_)
  rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

def OnAxis (a u x : ℝ) : Prop := ∃ k : ℤ, x = u + a * k

def Axis (A a u : ℝ) : Finset ℝ :=
  ((Icc ⌊-u/a⌋ ⌊(A-u)/a⌋).image (fun n : ℤ ↦ u + a*n)).filter (fun x ↦ 0 ≤ x ∧ x ≤ A)

theorem mem_axis {A a u x : ℝ} (ha : 0 < a) :
    x ∈ Axis A a u ↔ 0 ≤ x ∧ x ≤ A ∧ OnAxis a u x := by
  rw [Axis, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨k, _, he⟩, hl, hr⟩
    exact ⟨hl, hr, k, he.symm⟩
  · rintro ⟨hl, hr, k, he⟩
    refine ⟨⟨k, mem_Icc.mpr ⟨?_, ?_⟩, he.symm⟩, hl, hr⟩
    · have hval : -u/a ≤ (k:ℝ) := by rw [div_le_iff₀ ha]; linarith
      simpa using Int.floor_mono hval
    · apply Int.le_floor.mpr
      rw [le_div_iff₀ ha]; linarith

theorem axis_card {A a u : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ((Axis A a u).card : ℝ) ≤ A/a + 2 := by
  unfold Axis
  refine (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans ?_
  have hle : ⌊-u/a⌋ ≤ ⌊(A-u)/a⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hc := Int.card_Icc_of_le ⌊-u/a⌋ ⌊(A-u)/a⌋ (by omega)
  have he := congrArg (fun z : ℤ ↦ (z:ℝ)) hc
  push_cast at he
  rw [he]
  have h1 := Int.floor_le ((A-u)/a)
  have h2 := Int.lt_floor_add_one (-u/a)
  simp only [sub_div, neg_div] at h1 h2 ⊢
  linarith only [h1,h2]

def grid (D : ι → Test) (A B a u v : ℝ) : ι → Test :=
  traceAt D (Axis A a u) (Axis B a v)

theorem grid_bound {P : Finset ι} {D : ι → Test} (hD : ∀ i, Lower (D i))
    {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 < a) (u v : ℝ) :
    ((P.image (grid D A B a u v)).card:ℝ) ≤ (2:ℝ)^((A+B)/a + 4) := by
  have hn := trace_bound D hD P (Axis A a u) (Axis B a v)
  refine (Nat.cast_le (α:=ℝ) |>.mpr hn).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, add_div]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [axis_card (u:=u) hA ha, axis_card (u:=v) hB ha])

end Mesh838
