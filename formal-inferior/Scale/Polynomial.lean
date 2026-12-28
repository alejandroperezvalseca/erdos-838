module
public import Scale.Peak

/-! The weighted minimum is attained and is monotone under enlargement. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Real

theorem coefficients {P : Finset Point} {N : ℕ} (h : P.card ≤ N) (u : ℝ) :
    ∑ k ∈ range (N+1), entry P u k = Z P u := by
  have hh : ∀ S ∈ polygons P, S.card ∈ range (N+1) :=
    fun S hs ↦ mem_range.mpr (Nat.lt_succ_iff.mpr
      ((card_le_card (mem_powerset.mp (mem_filter.mp hs).1)).trans h))
  simp_rw [entry_sum]
  exact sum_fiberwise_of_maps_to hh _

def options (t : ℝ) (N : ℕ) : Set ℝ :=
  {z | ∃ P : Finset Point, P.card = N ∧ NoThree (P : Set Point) ∧ Z P (t/N) = z}

def A (t : ℝ) (N : ℕ) : ℝ := sInf (options t N)

theorem options_nonempty (t : ℝ) (N : ℕ) : (options t N).Nonempty := by
  obtain ⟨P,hp,hn,_⟩ := minimum_attained N
  exact ⟨_,P,hp,hn,rfl⟩

theorem options_finite (t : ℝ) (N : ℕ) : (options t N).Finite := by
  let eval (v : Fin (N+1) → Fin (2^N+1)) : ℝ :=
    ∑ k : Fin (N+1), ((v k).val:ℝ) * (t/N)^k.val
  apply (Set.finite_range eval).subset
  rintro _ ⟨P,hp,_,rfl⟩
  have h (k : ℕ) : atSize P k < 2^N+1 := by
    have hh : atSize P k ≤ P.powerset.card :=
      (card_filter_le _ _).trans (card_filter_le _ _)
    rw [card_powerset,hp] at hh
    exact Nat.lt_succ_iff.mpr hh
  refine ⟨fun k ↦ ⟨atSize P k.val,h _⟩,?_⟩
  change (∑ k : Fin (N+1), entry P (t/N) k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  exact coefficients hp.le _

theorem A_attained (t : ℝ) (N : ℕ) :
    ∃ P : Finset Point, P.card = N ∧ NoThree (P : Set Point) ∧ Z P (t/N) = A t N :=
  by
    let B := (options_finite t N).toFinset
    have e (x : ℝ) : x ∈ B ↔ x ∈ options t N := Set.Finite.mem_toFinset _
    obtain ⟨x,hx⟩ := options_nonempty t N
    obtain ⟨z,hz,hmin⟩ := B.exists_min_image id ⟨x,(e x).mpr hx⟩
    have hem := (e z).mp hz
    have he : A t N = z := le_antisymm (csInf_le (options_finite t N).bddBelow hem)
      (le_csInf (options_nonempty t N) fun y hy ↦ hmin y ((e y).mpr hy))
    rw [he]
    exact hem

theorem A_le {P : Finset Point} {N : ℕ} (h : P.card = N) (hn : NoThree (P : Set Point))
    (t : ℝ) : A t N ≤ Z P (t/N) :=
  csInf_le (options_finite t N).bddBelow ⟨P,h,hn,rfl⟩

theorem A_mono {t : ℝ} (ht : 0 ≤ t) {m N : ℕ} (hm : 0 < m) (h : m ≤ N) :
    A t m ≤ A t N := by
  obtain ⟨P,hp,hn,hz⟩ := A_attained t N
  obtain ⟨Q,hq,hc,hle⟩ := thin_Z hm (h.trans_eq hp.symm) ht
  rw [hp,hz] at hle
  exact (A_le hc (inherited hn hq) _).trans hle

theorem A_diag {n : ℕ} (h : 0 < n) : A n n = f n := by
  have hn : (n:ℝ) ≠ 0 := by positivity
  apply le_antisymm
  · obtain ⟨P,hp,ht,he⟩ := minimum_attained n
    have hu := A_le hp ht n
    rwa [div_self hn,Z_one,he] at hu
  · obtain ⟨P,hp,ht,he⟩ := A_attained n n
    rw [← he]
    exact (full_bounds h le_rfl).1 P hp ht

end LowerHalf.Weighted
