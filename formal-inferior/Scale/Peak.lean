module
public import Scale.Extension

/-! Passing to a single cardinality and back, with an explicit loss. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

theorem hereditary {R S : Set Point} (hs : Extreme S) (hr : R ⊆ S) : Extreme R :=
  fun p hp hh ↦ hs p (hr hp) (convexHull_mono (Set.sdiff_subset_sdiff_left hr) hh)

theorem truncated_lower {P : Finset Point} (hnt : NoThree (P : Set Point))
    {K : ℕ} (hk : f P.card ≤ 2^K) :
    f P.card ≤ (short P K).card := by
  by_cases h : ∀ S ∈ polygons P, S.card ≤ K
  · have eq : short P K = polygons P := filter_true_of_mem h
    rw [eq]
    exact Nat.sInf_le (s := counts P.card) ⟨P,rfl,hnt,rfl⟩
  push Not at h
  obtain ⟨S,hs,hk'⟩ := h
  obtain ⟨T,ht,hcard⟩ := exists_subset_card_eq hk'.le
  obtain ⟨hsp,he⟩ := mem_filter.mp hs
  have hh : T.powerset ⊆ short P K := by
    intro R hr
    have hrt := mem_powerset.mp hr
    have hrs := Subset.trans hrt ht
    exact mem_short.mpr ⟨⟨Subset.trans hrs (mem_powerset.mp hsp),hereditary he hrs⟩,
      (card_le_card hrt).trans_eq hcard⟩
  have hle := card_le_card hh
  rw [card_powerset,hcard] at hle
  exact hk.trans hle

theorem short_lower {P : Finset Point} (hnt : NoThree (P : Set Point))
    {K n : ℕ} (hn : 0 < n) (h : n ≤ P.card) (hk : f n ≤ 2^K) :
    (f n : ℝ) ≤ trunc P K ((n:ℝ)/P.card) := by
  obtain ⟨Q,hq,hc,hle⟩ := thin hn h K (Nat.cast_nonneg (α := ℝ) n)
  rw [div_self (by positivity : (n:ℝ) ≠ 0)] at hle
  have hval : trunc Q K 1 = ((short Q K).card : ℝ) := by simp [trunc]
  rw [hval] at hle
  have hn' := truncated_lower (inherited hnt hq) (K := K) (by rwa [hc])
  rw [hc] at hn'
  exact le_trans (by exact_mod_cast hn') hle

def atSize (P : Finset Point) (k : ℕ) : ℕ :=
  ((polygons P).filter fun S ↦ S.card = k).card

def entry (P : Finset Point) (u : ℝ) (k : ℕ) : ℝ := atSize P k * u^k

def peak (P : Finset Point) (K : ℕ) (u : ℝ) :=
  (range (K+1)).sup' ⟨0,mem_range.mpr (by omega)⟩ (entry P u)

theorem entry_sum (P : Finset Point) (k : ℕ) (u : ℝ) :
    entry P u k = ∑ S ∈ polygons P with S.card = k, u^S.card := by
  calc
    _ = ∑ _S ∈ polygons P with _S.card = k, u^k := by
      rw [sum_const,nsmul_eq_mul,entry,atSize]
    _ = _ := sum_congr rfl fun S hs ↦ by rw [(mem_filter.mp hs).2]

theorem peak_upper (P : Finset Point) (K : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    peak P K u ≤ Z P u := by
  apply sup'_le
  intro k _
  rw [entry_sum,Z]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ pow_nonneg hu _

theorem peak_lower (P : Finset Point) (K : ℕ) (u : ℝ) :
    trunc P K u ≤ ((K:ℝ)+1) * peak P K u := by
  have h : ∀ S ∈ short P K, S.card ∈ range (K+1) :=
    fun S hs ↦ mem_range.mpr (Nat.lt_succ_iff.mpr (mem_short.mp hs).2)
  rw [trunc, ← sum_fiberwise_of_maps_to h]
  calc
    _ ≤ ∑ _k ∈ range (K+1), peak P K u := by
      apply sum_le_sum
      intro k hk
      have hh : (short P K).filter (fun S ↦ S.card = k) =
          (polygons P).filter (fun S ↦ S.card = k) := by
        ext S
        rw [short,mem_filter,mem_filter,mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by rw [h.2]; exact Nat.le_of_lt_succ (mem_range.mp hk)⟩,h.2⟩⟩
      rw [hh, ← entry_sum]
      exact le_sup' (entry P u) hk
    _ = _ := by simp

end LowerHalf.Weighted
