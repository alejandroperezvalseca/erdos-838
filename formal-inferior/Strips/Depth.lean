import Strips.Band
import Strips.Multiscale

/-! Weight the maximum monochromatic clique sizes by the integer widths of the selected panels. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real Erdos838
open scoped Classical EuclideanGeometry

open JSP694.RefProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) (B : Fin RD.q → Bool) (u : ℝ)

def depth (S : Finset ι) := ∑ r, (board RD B u).A r * bandMaxClique RD S r

theorem depth_mono {U S : Finset ι} (h : U ⊆ S) : depth RD B u U ≤ depth RD B u S :=
  sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (bandMaxClique_mono RD h r)

theorem depth_bound (hu : 0 < u) (S : Finset ι) :
    (depth RD B u S:ℝ) ≤ outlay RD B / u * RD.H := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (boards_bound RD B u hu) (Nat.cast_nonneg RD.H))
  rw [depth, Nat.cast_sum,sum_mul]
  refine sum_le_sum fun r _ ↦ ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (Nat.cast_le.mpr (bandMaxClique_le_H RD S r)) (Nat.cast_nonneg _) (by positivity)

theorem depth_falls {s : ℕ} {r : Fin RD.q} {U V S : Finset ι}
    (hu : 0 < u) (hr : B r = true) (hs : 0 < s) (hdis : Disjoint U V)
    (hU : U.Nonempty) (hV : V.Nonempty) (hUS : U ⊆ S) (hVS : V ⊆ S)
    (h : Pure RD u s r U V) : depth RD B u U < depth RD B u S := by
  obtain ⟨i,hi⟩ := hU
  obtain ⟨j,hj⟩ := hV
  have hn : j ∉ U := fun hmem ↦ disjoint_left.mp hdis hmem hj
  have he : i ≠ j := by rintro rfl; exact hn hi
  have hpos : 0 < (board RD B u).A r := by
    simp only [board,hr,ite_true]
    rcases lt_or_gt_of_ne (RD.hdx _ _ he) with hlt | hgt
    · have ha := advance RD u hu hlt (h i hi j hj).1 (h i hi j hj).2
      have hb := cX_bound RD u hu r j i
      omega
    · have h' := pure_rev RD u h j hj i hi
      have ha := advance RD u hu hgt h'.1 h'.2
      have hb := cX_bound RD u hu r i j
      omega
  apply sum_lt_sum (fun t _ ↦ Nat.mul_le_mul_left _ (bandMaxClique_mono RD hUS t))
  exact ⟨r, mem_univ _, Nat.mul_lt_mul_of_pos_left
    (bandMaxClique_drop_of_incident RD hUS r (hVS hj) hn (fun a ha ↦ (h a ha j hj).1)) hpos⟩

def Splittable (P : Finset ι) (p w : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ S ⊆ P, (2:ℝ)^(p*h+w) < (S.card:ℝ) →
    ∃ r : Fin RD.q, ∃ U ⊆ S, ∃ V ⊆ S,
      U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U.card + V.card = S.card ∧
        ∀ i ∈ U, ∀ j ∈ V, RD.band i j = r ∧ h ≤ RD.dCost i j

theorem split_rule {P : Finset ι} {b n s : ℕ} {p w : ℝ}
    (hu : 0 < u) (hb : RD.b₀*RD.L ≤ (b:ℝ)*u)
    (hP : P.card ≤ 2^n) (hB : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → B (RD.band i j) = true)
    (hsp : Splittable RD P p w) (hs : 0 < s) :
    (board RD B u).Rule (test RD.pos) P (depth RD B u) (expense (Palette b) (arity b) n)
      s (w+p*u*s) := by
  intro S hS hne hlarge
  have hmin : (2:ℝ)^(p*((s:ℝ)*u)+w) < (S.card:ℝ) := by
    rw [show p*((s:ℝ)*u)+w = w+p*u*s by ring]
    exact (lt_logb_iff_rpow_lt (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hne))).mp hlarge
  obtain ⟨r,U,hU,V,hV,hu',hv',hd,hc,h⟩ := hsp _ (by positivity) _ hS hmin
  have hr : B r = true := by
    obtain ⟨i,hi⟩ := hu'
    obtain ⟨j,hj⟩ := hv'
    rw [← (h i hi j hj).1]
    exact hB i (hS (hU hi)) j (hS (hV hj)) (by rintro rfl; exact disjoint_left.mp hd hi hj)
  have hcU := (card_le_card (hU.trans hS)).trans hP
  have hcV := (card_le_card (hV.trans hS)).trans hP
  exact ⟨U,hU,V,hV,hu',hv',hc,depth_falls RD B u hu hr hs hd hu' hv' hU hV h,
    depth_falls RD B u hu hr hs hd.symm hv' hu' hV hU (pure_rev RD u h),
    band_tests RD B u hu hb hr hs hd h hcU hcV⟩

end Mesh838.Corridor
