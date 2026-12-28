module
public import Scale.Encoding

/-! Weighted cost of duplicating every point once. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

def amount (u : ℝ) (e : Description) : ℝ := u ^ (e.1.card + e.2.1.card)

lemma choose_singletons (R D : Finset Point) (h : D ⊆ R) (u : ℝ) :
    ∑ C ∈ (R \ D).powerset, amount u ⟨R,D,C⟩ =
      (2 * u) ^ R.card * (u/2) ^ D.card := by
  simp only [amount, sum_const, nsmul_eq_mul,card_powerset, card_sdiff_of_subset h,
    Nat.cast_pow, Nat.cast_ofNat]
  have hle := card_le_card h
  rw [mul_pow,div_pow,pow_add, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hle]
  ring

lemma choose_repeats {R : Finset Point} (hf : Set.InjOn Prod.fst (R : Set Point))
    {u : ℝ} (hu : 0 ≤ u) :
    (∑ e ∈ (ends R).powerset.sigma fun D ↦ (R \ D).powerset, amount u ⟨R,e⟩)
       ≤ (1+u/2)^2 * (2*u)^R.card := by
  rw [sum_sigma]
  have hpow : (∑ D ∈ (ends R).powerset, (u/2)^D.card) = (1+u/2)^(ends R).card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ ↦ u/2) (ends R)).symm
  calc
    _ = ∑ D ∈ (ends R).powerset, (2*u)^R.card * (u/2)^D.card := by
      exact sum_congr rfl fun D hD ↦ choose_singletons R D
        (Subset.trans (mem_powerset.mp hD) (ends_sub R)) u
    _ = (1+u/2)^(ends R).card * (2*u)^R.card := by rw [← mul_sum,hpow,mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by linarith) (ends_card hf)

theorem code_sum {P : Finset Point} (hf : Set.InjOn Prod.fst (P : Set Point))
    {u : ℝ} (hu : 0 ≤ u) :
    (∑ e ∈ allowed P, amount u e) ≤ (1+u/2)^2 * Z P (2*u) := by
  rw [allowed,sum_sigma,Z,mul_sum]
  exact sum_le_sum fun R hR ↦ choose_repeats (hf.mono (mem_powerset.mp (mem_filter.mp hR).1)) hu

theorem duplicate_Z {P : Finset Point} {d u : ℝ} (hu : 0 ≤ u)
    (hn : NoThree (P : Set Point)) (hf : Set.InjOn Prod.fst (P : Set Point))
    (hd : 0 < d) (hs : Stable P d) :
    Z (duplicate d P) u ≤ (1+u/2)^2 * Z P (2*u) := by
  let src := (pairs P).powerset.filter fun S ↦ Extreme (S.image (copies d) : Set Point)
  have he : polygons (duplicate d P) = src.image (image (copies d)) := by
    rw [polygons,duplicate,powerset_image,filter_image]
  calc
    _ ≤ ∑ S ∈ src, u ^ (S.image (copies d)).card := by
      rw [Z,he]
      exact sum_image_le_of_nonneg fun _ _ ↦ pow_nonneg hu _
    _ ≤ ∑ e ∈ allowed P, amount u e := by
      apply sum_le_sum_of_injOn desc desc_inj.injOn
      · intro e he'
        obtain ⟨S,hS,rfl⟩ := mem_image.mp he'
        obtain ⟨hS,hE⟩ := mem_filter.mp hS
        exact code_valid hn hf hd hs (mem_powerset.mp hS) hE
      · intro S hS
        have hSP := mem_powerset.mp (mem_filter.mp hS).1
        rw [card_image_of_injOn ((copies_inj hf hd).mono hSP),card_split]
        exact le_rfl
      · exact fun _ _ _ ↦ pow_nonneg hu _
    _ ≤ _ := code_sum hf hu

theorem double_step (P : Finset Point) (hn : NoThree (P : Set Point)) :
    ∃ Q : Finset Point, Q.card = 2 * P.card ∧ NoThree (Q : Set Point) ∧
      ∀ u : ℝ, 0 ≤ u → Z Q u ≤ (1+u/2)^2 * Z P (2*u) := by
  obtain ⟨R,hr,hnt,hf,hz⟩ := straighten P hn
  obtain ⟨d,hd,hs⟩ := exists_stable R
  refine ⟨duplicate d R, by rw [duplicate_card hf hd,hr],duplicate_nt hnt hf hs,?_⟩
  intro u hu
  rw [← hz]
  exact duplicate_Z hu hnt hf hd hs

end LowerHalf.Weighted
