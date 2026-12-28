module
public import Strips.Contacts
public import Grids.Panels

@[expose] public section
/-! Integer contact coordinates of the two opposite chain ranks. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {ι J : Type*} [Fintype ι]

def rank (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) (i : ι) (t : ℝ) :=
  W (best_ends X F i t W).choose

theorem rank_max {X : ι → ℝ} {F : ι → ι → ℝ} {W : Finset ι → ℝ}
    {i : ι} {t : ℝ} {S : Finset ι} (h : Ends X F S i t) :
    W S ≤ rank X F W i t :=
  (best_ends X F i t W).choose_spec.2 S h

theorem rank_anti (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) (i : ι) :
    Antitone (rank X F W i) :=
  fun _ t h ↦ rank_max (ends_mono (best_ends X F i t W).choose_spec.1 h)

def tick (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) (u : ℝ) (i : ι) (t : ℝ) :=
  ⌊rank X F W i t / u⌋₊

theorem tick_anti (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) {u : ℝ}
    (hu : 0 < u) (i : ι) : Antitone (tick X F W u i) :=
  fun _ _ h ↦ Nat.floor_mono (div_le_div_of_nonneg_right (rank_anti X F W i h) hu.le)

theorem tick_le {X : ι → ℝ} {F : ι → ι → ℝ} {W : Finset ι → ℝ} {u a : ℝ}
    (hu : 0 < u) (ha : ∀ S, Descending X F S → W S ≤ a) (i : ι) (t : ℝ) :
    tick X F W u i t ≤ ⌊a/u⌋₊ :=
  Nat.floor_mono (div_le_div_of_nonneg_right
    (ha _ (best_ends X F i t W).choose_spec.1.1) hu.le)

theorem floor_increase {v w h u : ℝ} {s : ℕ} (hu : 0 < u) (hv : 0 ≤ v)
    (hh : (s:ℝ)*u ≤ h) (he : v+h ≤ w) :
    ⌊v/u⌋₊ + s ≤ ⌊w/u⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_add,le_div_iff₀ hu,add_mul]
  have h := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hv hu.le))
  exact (add_le_add h hh).trans he

theorem tick_step {X : ι → ℝ} {F : ι → ι → ℝ} {r : J} {R : ι → ι → J}
    {d : ι → ι → ℝ} {i j : ι} {s : ℕ} {u : ℝ}
    (hu : 0 < u) (hi : Function.Injective X) (hb : Between X F)
    (hd : ∀ i j, X i < X j → 0 ≤ d i j)
    (hij : X i < X j) (hr : R i j = r) (hs : (s:ℝ)*u ≤ d i j) :
    tick X F (wt X r R d) u i (F i j) + s ≤ tick X F (wt X r R d) u j (F i j) := by
  let W := wt X r R d
  let S := (best_ends X F i (F i j) W).choose
  have he : Ends X F S i (F i j) := (best_ends X F i (F i j) W).choose_spec.1
  exact floor_increase hu (wt_nonneg hd S) hs
    ((wt_extend hd hij hr he).trans (rank_max (ends_extend hi hb hij he)))

def staircase (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ) (u : ℝ) (i : ι) : Pattern :=
  fun x y ↦ ∃ t, x ≤ tick X F W u i t ∧ y ≤ tick X (revF F) W u i (-t)

theorem lower_staircase (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ)
    (u : ℝ) (i : ι) : Lower (staircase X F W u i) := by
  rintro _ _ _ _ hx hy ⟨t,h1,h2⟩
  exact ⟨t,hx.trans h1,hy.trans h2⟩

theorem outside (X : ι → ℝ) (F : ι → ι → ℝ) (W : Finset ι → ℝ)
    {u : ℝ} (hu : 0 < u) (i : ι) (t : ℝ) :
    ¬ staircase X F W u i (tick X F W u i t + 1) (tick X (revF F) W u i (-t) + 1) := by
  rintro ⟨v,h1,h2⟩
  rcases le_total t v with h|h
  · exact (Nat.not_lt_of_le (tick_anti X F W hu i h)) h1
  · exact (Nat.not_lt_of_le (tick_anti X (revF F) W hu i (neg_le_neg h))) h2

end Mesh838.Corridor
