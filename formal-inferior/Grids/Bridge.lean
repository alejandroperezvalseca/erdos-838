import Upper838
import JSP694.Geometry

/-! The two extremal problems agree at every finite n. The independent
upper bound uses pairs of real numbers. Formal Conjectures uses Euclidean
space, collinearity and the cardinality of a set. -/

open scoped EuclideanGeometry
open Erdos838 EuclideanGeometry Finset
open LowerHalf (Point NoThree Extreme polygons)

noncomputable section
namespace Mesh838

def plane : Point ≃ₗ[ℝ] ℝ² where
  toFun p := mkPt p.1 p.2
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv _ := pt_ext rfl rfl
  map_add' _ _ := pt_ext rfl rfl
  map_smul' _ _ := pt_ext rfl rfl

theorem signed_area (p q r : Point) :
    orient (plane p) (plane q) (plane r) =
    (r.2-q.2)*(q.1-p.1) - (q.2-p.2)*(r.1-q.1) := by
  change (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1) = _
  ring

theorem admissible {S : Set Point} :
    NonTrilinear (plane '' S) ↔ NoThree S := by
  constructor
  · intro hn x hx y hy z hz hxy hyz hxz he
    apply hn ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩ (plane.injective.ne hxy)
      (plane.injective.ne hyz) (plane.injective.ne hxz)
    apply collinear_of_orient_eq_zero
    rw [signed_area, he, sub_self]
  · rintro hn _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hxy hyz hxz hc
    have hz' := orient_eq_zero_of_collinear hc
    rw [signed_area, sub_eq_zero] at hz'
    exact hn x hx y hy z hz (fun h ↦ hxy (congrArg plane h))
      (fun h ↦ hyz (congrArg plane h)) (fun h ↦ hxz (congrArg plane h)) hz'.symm

theorem vertex (S : Set Point) (p : Point) :
    plane p ∈ convexHull ℝ (plane '' S \ {plane p}) ↔ p ∈ convexHull ℝ (S \ {p}) := by
  have hh : plane '' convexHull ℝ (S \ {p}) = convexHull ℝ (plane '' S \ {plane p}) := by
    have h : plane '' convexHull ℝ (S \ {p}) = convexHull ℝ (plane '' (S \ {p})) :=
      plane.toLinearMap.image_convexHull _
    rw [h, Set.image_sdiff plane.injective, Set.image_singleton]
  rw [← hh]
  exact plane.injective.mem_set_image

theorem independent (S : Set Point) : ConvexIndep (plane '' S) ↔ Extreme S := by
  constructor
  · exact fun h p hp hc ↦ h _ ⟨p,hp,rfl⟩ ((vertex S p).mpr hc)
  · rintro h _ ⟨p,hp,rfl⟩ hc
    exact h p hp ((vertex S p).mp hc)

theorem same_count (P : Finset Point) :
    numConvexSubsets (P.image plane) = (polygons P).card := by
  classical
  rw [numConvexSubsets_eq_card_filter, powerset_image, filter_image,
      card_image_of_injective _ (image_injective plane.injective)]
  simp only [coe_image, independent, polygons]

theorem same_minimum (n : ℕ) : Erdos838.f n = LowerHalf.f n := by
  classical
  apply le_antisymm
  · obtain ⟨P,hP,hnt,hc⟩ := LowerHalf.minimum_attained n
    rw [← hc, ← same_count]
    apply Erdos838.f_le
    · rwa [card_image_of_injective _ plane.injective]
    · rwa [coe_image, admissible]
  · obtain ⟨P,hP,hnt,hc⟩ := Nat.sInf_mem (f_adm_nonempty n)
    let Q := P.image plane.symm
    have hQ : Q.image plane = P := by
      simp [Q, image_image, Function.comp_def]
    apply Nat.sInf_le (s := LowerHalf.counts n)
    exact ⟨Q, by unfold Q; rwa [card_image_of_injective _ plane.symm.injective],
      by rw [← admissible, ← coe_image, hQ]; exact hnt,
      by rw [← same_count, hQ]; exact hc⟩

end Mesh838
