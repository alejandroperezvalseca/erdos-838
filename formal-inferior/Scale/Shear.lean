module
public import Upper838

/-! Weights and a change of horizontal direction. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

/-- The generating polynomial, including the empty polygon. -/
def Z (P : Finset Point) (u : ℝ) : ℝ :=
  ∑ R ∈ polygons P, u ^ R.card

theorem Z_one (P : Finset Point) : Z P 1 = ((polygons P).card : ℝ) := by
  simp [Z]

theorem Z_nonneg (P : Finset Point) {u : ℝ} (h : 0 ≤ u) : 0 ≤ Z P u :=
  sum_nonneg fun _ _ ↦ pow_nonneg h _

def turn (s : ℝ) : Point ≃ₗ[ℝ] Point where
  toFun p := (p.1 + s * p.2, p.2)
  invFun p := (p.1 - s * p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp; ring
  map_smul' t p := by ext <;> simp; ring

theorem extreme_turn (s : ℝ) (S : Set Point) :
    Extreme (turn s '' S) ↔ Extreme S := by
  have test (p : Point) :
      turn s p ∈ convexHull ℝ (turn s '' S \ {turn s p}) ↔
      p ∈ convexHull ℝ (S \ {p}) := by
    have e : turn s '' convexHull ℝ (S \ {p}) =
        convexHull ℝ (turn s '' S \ {turn s p}) := by
      have h : turn s '' convexHull ℝ (S \ {p}) =
          convexHull ℝ (turn s '' (S \ {p})) :=
        (turn s).toLinearMap.image_convexHull _
      rw [h, Set.image_sdiff (turn s).injective, Set.image_singleton]
    rw [← e]
    exact (turn s).injective.mem_set_image
  constructor
  · exact fun h p hp hc ↦ h _ ⟨p,hp,rfl⟩ ((test p).mpr hc)
  · rintro h _ ⟨p,hp,rfl⟩ hc
    exact h p hp ((test p).mp hc)

theorem Z_turn (s : ℝ) (P : Finset Point) (u : ℝ) :
    Z (P.image (turn s)) u = Z P u := by
  have h : polygons (P.image (turn s)) = (polygons P).image (image (turn s)) := by
    unfold polygons
    rw [powerset_image, filter_image]
    simp only [coe_image, extreme_turn]
  rw [Z, h, sum_image (image_injective (turn s).injective).injOn]
  simp only [card_image_of_injective _ (turn s).injective, Z]

theorem straighten (P : Finset Point) (hn : NoThree (P : Set Point)) :
    ∃ Q : Finset Point, Q.card = P.card ∧ NoThree (Q : Set Point) ∧
        Set.InjOn Prod.fst (Q : Set Point) ∧ ∀ u, Z Q u = Z P u := by
  let bad := (P ×ˢ P).image (fun t ↦ (t.2.1-t.1.1)/(t.1.2-t.2.2))
  obtain ⟨s,hs⟩ := bad.exists_notMem
  refine ⟨P.image (turn s), card_image_of_injective _ (turn s).injective, ?_, ?_, Z_turn s P⟩
  · rw [coe_image]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hxy hyz hxz he
    apply hn x hx y hy z hz (fun h ↦ hxy (congrArg (turn s) h))
      (fun h ↦ hyz (congrArg (turn s) h)) (fun h ↦ hxz (congrArg (turn s) h))
    change (y.2-x.2)*(z.1+s*z.2-(y.1+s*y.2)) =
      (z.2-y.2)*(y.1+s*y.2-(x.1+s*x.2)) at he
    linear_combination he
  · rw [coe_image]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    change x.1 + s*x.2 = y.1 + s*y.2 at he
    by_cases h : x.2 = y.2
    · exact congrArg (turn s) (Prod.ext (by rw [h] at he; linarith) h)
    exfalso
    apply hs
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    change (y.1-x.1)/(x.2-y.2) = s
    rw [div_eq_iff (sub_ne_zero.mpr h)]
    linarith

end LowerHalf.Weighted
