module
public import Strips.Frame

@[expose] public section
/-! The sum of the information bounds at the integer scales 1 through m. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

def cost (w d e : ℝ) (s : ℕ) :=
  w*(s:ℝ)^2 + d*((2/3)*(s:ℝ)^3 + (s:ℝ)^2/2 - (s:ℝ)/6) +
    e*(s:ℝ)*(s+1)*(2*s+1)/6

theorem cost_step (w d e : ℝ) (s : ℕ) :
    cost w d e (s+1) = cost w d e s +
      (2*(s:ℝ)+1)*(w+d*(s+1)) + ((s:ℝ)+1)^2*e := by
  unfold cost
  push_cast
  ring

variable {ι J κ : Type*} [Fintype J] [DecidableEq J]

namespace Board

variable (D : Board ι J) (f : κ → ι → Bool) {P : Finset ι}
    {m k : ℕ} {e w d : ℝ} {φ : Finset ι → ℕ}
    (hφ : ∀ S ⊆ P, φ S ≤ φ P)
    (hcell : Cells P f (φ P*k) e)
    (hr : ∀ s, 0 < s → s ≤ m → D.Rule f P φ k s (w+d*s))

include hφ hcell hr in
theorem scale_bound (s : ℕ) (hs : s ≤ m) (S : Finset ι) (hsp : S ⊆ P) (hne : S.Nonempty) :
    -cost w d e s ≤ D.total S s - (s:ℝ)^2*logb 2 (S.card:ℝ) := by
  induction s generalizing S with
  | zero => simp [total,cost]
  | succ s ih =>
    rw [cost_step]
    have hpre : ∀ T ⊆ P, T.Nonempty → logb 2 (T.card:ℝ) ≤ w + d * ((s+1:ℕ):ℝ) →
        -(2*(s:ℝ)+1)*(w+d*(s+1)) + -cost w d e s ≤
        D.total T (s+1) - ((s+1:ℕ):ℝ)^2*logb 2 (T.card:ℝ) := by
      intro T htp hT hsize
      have hm : D.total T s ≤ D.total T (s+1) := by
        rcases Nat.eq_zero_or_pos s with rfl|hs'
        · rw [D.total_eq (by norm_num : 0 < 0+1)]
          simp only [total, range_zero,sum_empty]
          exact sum_nonneg fun r _ ↦ Region.price_nonneg _ (by norm_num) _ _ _
        exact D.total_mono hs' (by omega) _
      have hprev := ih (by omega) T htp hT
      push_cast at hsize ⊢
      linarith only [hm, hprev, mul_le_mul_of_nonneg_left hsize
        (by positivity : 0 ≤ 2*(s:ℝ)+1)]
    have hb := D.step_bound f (Nat.succ_pos s) hcell (hr _ (Nat.succ_pos s) hs)
      hpre (hφ S hsp) hsp hne
    push_cast at hb ⊢
    linarith only [hb]

include hφ hcell hr in
theorem multiscale (hm : 0 < m) (hne : P.Nonempty) :
    (m:ℝ)^2 * logb 2 (P.card:ℝ) - cost w d e m ≤
      (m:ℝ) * ∑ r, ((D.A r:ℝ) + (D.B r:ℝ)) := by
  linarith only [D.scale_bound f hφ hcell hr m le_rfl P (Subset.refl _) hne, D.total_upper hm P]

end Board

end Mesh838.Corridor
