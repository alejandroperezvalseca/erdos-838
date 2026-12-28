import Strips.Frame
import JSP694.Geometry

/-! Simultaneous strict affine tests, permitting points on the test lines. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real Erdos838
open scoped Classical EuclideanGeometry

structure Line where
  a : ℝ
  b : ℝ
  c : ℝ

def Line.eval (l : Line) (z : ℝ²) : ℝ := l.a*z 0 + l.b*z 1 + l.c

variable {ι : Type*}

def test (P : ι → ℝ²) (l : Line) (p : ι) := decide (0 < l.eval (P p))

theorem offset (S : Finset ℝ²) (l : Line) :
    ∃ c : ℝ, ∀ z ∈ S, l.a*z 0 + l.b*z 1 + c ≠ 0 ∧
      (0 < l.a*z 0 + l.b*z 1 + c ↔ 0 < l.eval z) := by
  let T := S.filter fun z ↦ 0 < l.eval z
  rcases T.eq_empty_or_nonempty with h|h
  · refine ⟨l.c-1,?_⟩
    intro z hz
    have hneg : ¬ 0 < l.eval z := fun hp ↦ (notMem_empty z) (h ▸
      (show z ∈ T from mem_filter.mpr ⟨hz,hp⟩))
    unfold Line.eval at *
    constructor
    · linarith
    · constructor <;> intro he <;> linarith
  obtain ⟨v,hv,hm⟩ := exists_min_image T l.eval h
  have hp := (mem_filter.mp hv).2
  refine ⟨l.c-l.eval v/2,?_⟩
  intro z hz
  by_cases he : 0 < l.eval z
  · have hh := hm z (mem_filter.mpr ⟨hz,he⟩)
    have h1 : 0 < l.a*z 0 + l.b*z 1 + (l.c-l.eval v/2) := by
      unfold Line.eval at *
      linarith
    exact ⟨h1.ne',iff_of_true h1 he⟩
  · have h1 : l.a*z 0 + l.b*z 1 + (l.c-l.eval v/2) < 0 := by
      unfold Line.eval at *
      linarith
    exact ⟨h1.ne,iff_of_false h1.not_gt he⟩

theorem line_bound (S : Finset ℝ²) (k : ℕ) (g : Fin k → Line) :
    (S.image (fun z i ↦ decide (0 < (g i).eval z))).card ≤ (k+1)^2 := by
  choose c hc using (fun i ↦ offset S (g i))
  have h := sign_patterns_card_le S k (fun i ↦ (g i).a) (fun i ↦ (g i).b) c
    (fun i z hz ↦ (hc i z hz).1)
  have he : S.image (fun z i ↦ decide (0 < (g i).eval z)) =
      S.image (fun z i ↦ decide (0 < (g i).a*z 0 + (g i).b*z 1 + c i)) := by
    refine image_congr (fun z hz ↦ ?_)
    funext i
    exact decide_eq_decide.mpr (hc i z hz).2.symm
  rw [he]
  refine h.trans ?_
  have hd := Nat.div_le_self (k*(k+1)) 2
  nlinarith

theorem large_cell (P : ι → ℝ²) {S : Finset ι} (hs : S.Nonempty) (C : Finset Line) :
    ∃ T ⊆ S, T.Nonempty ∧ Flat (test P) C T ∧ S.card ≤ (C.card+1)^2 * T.card := by
  let g : Fin C.card → Line := fun i ↦ (C.equivFin.symm i).val
  let lab := fun x : ι ↦ fun i ↦ test P (g i) x
  let Z := S.image lab
  have hz : Z.card ≤ (C.card+1)^2 := by
    have h := line_bound (S.image P) C.card g
    rw [image_image] at h
    exact h
  let part := fun z ↦ S.filter (fun x ↦ lab x = z)
  obtain ⟨z,hz',hm⟩ := exists_max_image Z (fun z ↦ (part z).card) (hs.image lab)
  obtain ⟨x,hx,he⟩ := mem_image.mp hz'
  refine ⟨part z,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,he⟩⟩,?_,?_⟩
  · intro l hl i hi j hj
    have heq : lab i = lab j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have h := congrFun heq (C.equivFin ⟨l,hl⟩)
    simpa only [lab,g,Equiv.symm_apply_apply] using h
  · have hh := sum_le_card_nsmul Z (fun a ↦ (part a).card) (part z).card hm
    have heq : S.card = ∑ a ∈ Z, (part a).card :=
      card_eq_sum_card_fiberwise (fun i hi ↦ mem_image_of_mem lab hi)
    exact heq.le.trans (hh.trans (Nat.mul_le_mul_right _ hz))

theorem line_cells (P : ι → ℝ²) (U : Finset ι) {k : ℕ} {e : ℝ}
    (hk : ((k:ℝ)+1)^2 ≤ (2:ℝ)^e) : Cells U (test P) k e := by
  intro C hc S _ hs
  obtain ⟨T,ht,hne,hflat,hsize⟩ := large_cell P hs C
  refine ⟨T,ht,hne,hflat,?_⟩
  have ht' : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have he : (S.card:ℝ) ≤ (T.card:ℝ)*(2:ℝ)^e := by
    rw [mul_comm]
    have hbound : S.card ≤ (k+1)^2 * T.card :=
      hsize.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    exact le_trans (by exact_mod_cast hbound) (mul_le_mul_of_nonneg_right hk ht'.le)
  have hl := logb_le_logb_of_le (b:=2) (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hs)) he
  rwa [logb_mul ht'.ne' (by positivity),logb_rpow (by norm_num) (by norm_num)] at hl

end Mesh838.Corridor
