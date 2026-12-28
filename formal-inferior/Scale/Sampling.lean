module
public import Scale.Shear

/-! Thinning normalized weights by deleting one point at a time. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

/-- Only subsets with at most K vertices contribute. -/
def short (P : Finset Point) (K : ℕ) : Finset (Finset Point) :=
  (polygons P).filter fun S ↦ S.card ≤ K

def trunc (P : Finset Point) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ S ∈ short P K, u ^ S.card

theorem mem_short {P S : Finset Point} {K : ℕ} :
    S ∈ short P K ↔ (S ⊆ P ∧ Extreme (S : Set Point)) ∧ S.card ≤ K := by
  simp only [short,polygons,mem_filter,mem_powerset]

lemma erase_short (P : Finset Point) (a : Point) (K : ℕ) :
    short (P.erase a) K = (short P K).filter (fun S ↦ a ∉ S) := by
  ext S
  rw [mem_short,mem_filter,mem_short,subset_erase]
  tauto

lemma bernoulli_step {R : ℕ} (hR : 1 < R) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((R:ℝ) - k) * (t / ((R:ℝ)-1))^k ≤ R * (t / R)^k := by
  have hr : 1 < (R:ℝ) := by exact_mod_cast hR
  have hpos : (0:ℝ) < R := by linarith
  have hb : -2 ≤ -(1/(R:ℝ)) := by
    have hu : 1/(R:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  have h1 := one_add_mul_le_pow hb k
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg
    (div_nonneg ht (sub_nonneg.mpr hr.le)) k)
  have e1 : (R:ℝ) * (1 + k * -(1/(R:ℝ))) = R - k := by field_simp; ring
  have e2 : (1 + -(1/(R:ℝ))) * (t/((R:ℝ)-1)) = t/R := by
    have hr' : 0 < (R:ℝ)-1 := by linarith
    field_simp
    ring
  rwa [e1, mul_assoc (R:ℝ), ← mul_pow, e2] at h3

lemma erase_sum {P : Finset Point} (hP : 1 < P.card) (K : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ a ∈ P, trunc (P.erase a) K (t/((P.card:ℝ)-1)) ≤
      ∑ _a ∈ P, trunc P K (t/P.card) := by
  simp only [trunc,erase_short,sum_filter]
  rw [sum_comm, sum_const, nsmul_eq_mul, mul_sum]
  apply sum_le_sum
  intro S hs
  have hsp := (mem_short.mp hs).1.1
  have e : P.filter (fun a ↦ a ∉ S) = P \ S := by ext; simp
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_sdiff_of_subset hsp,
    Nat.cast_sub (card_le_card hsp)]
  exact bernoulli_step hP _ ht

theorem thin {P : Finset Point} {m : ℕ} (hm : 0 < m) (h : m ≤ P.card)
    (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Q ⊆ P, Q.card = m ∧ trunc Q K (t/m) ≤ trunc P K (t/P.card) := by
  generalize he : P.card = N at h
  induction N, h using Nat.le_induction generalizing P with
  | base => exact ⟨P,Subset.rfl,he,le_rfl⟩
  | succ N h ih =>
    have hP : 1 < P.card := by omega
    obtain ⟨a,ha,hgood⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < P.card))
      (erase_sum hP K ht)
    have he' : (P.erase a).card = N := by rw [card_erase_of_mem ha, he, Nat.add_sub_cancel]
    obtain ⟨Q,hq,hc,hle⟩ := ih he'
    refine ⟨Q,Subset.trans hq (erase_subset _ _),hc,hle.trans ?_⟩
    rw [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hgood
    simpa only [Nat.cast_add,Nat.cast_one] using hgood

lemma full {P : Finset Point} {K : ℕ} (hk : P.card ≤ K) (u : ℝ) :
    trunc P K u = Z P u := by
  have he : short P K = polygons P := by
    exact filter_true_of_mem fun S hS ↦
      (card_le_card (mem_powerset.mp (mem_filter.mp hS).1)).trans hk
  rw [trunc,he,Z]

theorem thin_Z {P : Finset Point} {m : ℕ} (hm : 0 < m) (h : m ≤ P.card)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ Q ⊆ P, Q.card = m ∧ Z Q (t/m) ≤ Z P (t/P.card) := by
  obtain ⟨Q,hq,hc,hle⟩ := thin hm h P.card ht
  rw [full (card_le_card hq), full le_rfl] at hle
  exact ⟨Q,hq,hc,hle⟩

end LowerHalf.Weighted
