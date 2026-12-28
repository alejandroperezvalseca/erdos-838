module
public import Strips.Debit

@[expose] public section
/-! Repeat the threshold split until a terminal cell suffices. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {ι J κ : Type*}

def Cells (P : Finset ι) (f : κ → ι → Bool) (k : ℕ) (e : ℝ) : Prop :=
  ∀ C : Finset κ, C.card ≤ k → ∀ S ⊆ P, S.Nonempty →
    ∃ T ⊆ S, T.Nonempty ∧ Flat f C T ∧ logb 2 (S.card:ℝ) ≤ logb 2 (T.card:ℝ) + e

namespace Board
variable [Fintype J] [DecidableEq J] (D : Board ι J) (f : κ → ι → Bool)
  {P S U V : Finset ι} {C E : Finset κ} {s k : ℕ} {e w d : ℝ} {φ : Finset ι → ℕ}

def Rule (P : Finset ι) (φ : Finset ι → ℕ) (k s : ℕ) (h : ℝ) : Prop :=
  ∀ S ⊆ P, S.Nonempty → h < logb 2 (S.card:ℝ) →
    ∃ U ⊆ S, ∃ V ⊆ S, U.Nonempty ∧ V.Nonempty ∧ U.card + V.card = S.card ∧
      φ U < φ S ∧ φ V < φ S ∧ ∃ E : Finset κ, E.card ≤ k ∧ D.Separates f E s U V

theorem debit_terminal (hs : 0 < s) {T : Finset ι} (ht : T ⊆ S) (hne : T.Nonempty)
    (hf : Flat f C T) :
    D.total T s - (s:ℝ)^2*logb 2 (S.card:ℝ) ≤ D.debit f C S s := by
  rw [D.debit_eq]
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum (fun j _ ↦ sum_le_sum (fun i _ ↦ ?_))
  exact logb_le_logb_of_le (by norm_num) (D.box_pos hs T i j)
    (Nat.cast_le.mpr (card_le_card (D.sub_traces f ht hne hf s i j)))

theorem debit_lower (hs : 0 < s) (hcell : Cells P f (φ P*k) e)
    {h b : ℝ} (hr : D.Rule f P φ k s h)
    (hbase : ∀ T ⊆ P, T.Nonempty → logb 2 (T.card:ℝ) ≤ h →
      b ≤ D.total T s - (s:ℝ)^2*logb 2 (T.card:ℝ)) :
    ∀ n : ℕ, ∀ S ⊆ P, S.Nonempty → φ S ≤ n → ∀ C : Finset κ, C.card + φ S*k ≤ φ P*k →
      b - (s:ℝ)^2*e ≤ D.debit f C S s := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hsp hS hsφ C hC
    rcases le_or_gt (logb 2 (S.card:ℝ)) h with hsmall|hlarge
    · obtain ⟨T,ht,hne,hf,hsize⟩ := hcell C (by omega) S hsp hS
      have hlog := logb_le_logb_of_le (b:=2) (by norm_num)
        (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr (card_le_card ht))
      apply le_trans _ (D.debit_terminal f hs ht hne hf)
      linarith only [hbase T (ht.trans hsp) hne (hlog.trans hsmall),
        mul_le_mul_of_nonneg_left hsize (sq_nonneg (s:ℝ))]
    obtain ⟨U,hu,V,hv,hU,hV,hcard,hφu,hφv,E,he,hd⟩ := hr S hsp hS hlarge
    have hc : ∀ t : ℕ, t < φ S → (C ∪ E).card + t*k ≤ φ P*k := by
      intro t ht
      have hmul := Nat.mul_le_mul_right k (show t+1 ≤ φ S from ht)
      rw [Nat.add_mul,one_mul] at hmul
      have := card_union_le C E
      omega
    have hu' := ih (φ U) (by omega) U (hu.trans hsp) hU le_rfl (C ∪ E) (hc _ hφu)
    have hv' := ih (φ V) (by omega) V (hv.trans hsp) hV le_rfl (C ∪ E) (hc _ hφv)
    have hd' : D.Separates f (C ∪ E) s U V := by
      intro A ha B hb hA hB hfa hfb
      exact hd A ha B hb hA hB (hfa.mono subset_union_right (Subset.refl _))
        (hfb.mono subset_union_right (Subset.refl _))
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hS) : 0 < (S.card:ℝ))
    apply le_trans _ (D.debit_add f hs subset_union_left hu hv hU hV hcard hd')
    rw [← hcard,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))

theorem step_bound (hs : 0 < s) (hcell : Cells P f (φ P*k) e)
    {h b : ℝ} (hr : D.Rule f P φ k s h)
    (hbase : ∀ T ⊆ P, T.Nonempty → logb 2 (T.card:ℝ) ≤ h →
      b ≤ D.total T s - (s:ℝ)^2*logb 2 (T.card:ℝ))
    (hφ : φ S ≤ φ P) (hsp : S ⊆ P) (hne : S.Nonempty) :
    b - (s:ℝ)^2*e ≤ D.total S s - (s:ℝ)^2*logb 2 (S.card:ℝ) := by
  refine le_trans (D.debit_lower f hs hcell hr hbase (φ S) S hsp hne le_rfl ∅
    (by simpa using Nat.mul_le_mul_right k hφ)) ?_
  rw [D.debit_eq]
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum (fun j _ ↦ sum_le_sum (fun i _ ↦ ?_))
  exact logb_le_logb_of_le (by norm_num) (D.volume_pos f hs ∅ hne _ _)
    (Nat.cast_le.mpr (card_le_card (D.traces_sub f hs _ _ i j)))

end Board

end Mesh838.Corridor
