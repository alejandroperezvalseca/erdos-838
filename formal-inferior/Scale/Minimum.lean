module
public import Scale.Peak

/-! A finite integer optimum for every choice of sample size and cutoff. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

/-- Clear the denominators of the weighted counts. -/
def score (n N K : ℕ) (P : Finset Point) : ℕ :=
  (range (K+1)).sup fun k ↦ atSize P k * n^k * N^(K-k)

def scores (n N K : ℕ) : Set ℕ :=
  {z | ∃ P : Finset Point, P.card = N ∧ NoThree (P : Set Point) ∧ score n N K P = z}

/-- The minimum of the largest weighted count for a single size. -/
def M (n N K : ℕ) : ℝ := ((sInf (scores n N K) : ℕ) : ℝ) / (N:ℝ)^K

lemma scale_entry {n N K k : ℕ} (hN : 0 < N) (hk : k ≤ K) (P : Finset Point) :
    ((atSize P k * n^k * N^(K-k) : ℕ) : ℝ) / (N:ℝ)^K = entry P ((n:ℝ)/N) k := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  push_cast
  rw [entry,div_pow,pow_sub₀ _ hn hk]
  field_simp

theorem scale_peak {n N K : ℕ} (hN : 0 < N) (P : Finset Point) :
    ((score n N K P : ℕ) : ℝ) / (N:ℝ)^K = peak P K ((n:ℝ)/N) := by
  let g (k : ℕ) := atSize P k * n^k * N^(K-k)
  obtain ⟨k,hk,hg⟩ := (range (K+1)).exists_max_image g ⟨0,mem_range.mpr (by omega)⟩
  have he : score n N K P = g k := by
    exact le_antisymm (Finset.sup_le hg) (Finset.le_sup (f := g) hk)
  rw [he]
  apply le_antisymm
  · rw [show (g k : ℝ) / (N:ℝ)^K = _ from
      scale_entry (n := n) hN (Nat.le_of_lt_succ (mem_range.mp hk)) P]
    exact le_sup' (entry P _) hk
  · apply sup'_le
    intro j hj
    rw [← scale_entry hN (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg j hj)) (by positivity)

theorem M_attained (n K : ℕ) {N : ℕ} (hN : 0 < N) :
    ∃ P : Finset Point, P.card = N ∧ NoThree (P : Set Point) ∧
      peak P K ((n:ℝ)/N) = M n N K := by
  have h : (scores n N K).Nonempty := by
    obtain ⟨Q,hq,hn,_⟩ := minimum_attained N
    exact ⟨_,Q,hq,hn,rfl⟩
  obtain ⟨P,hp,hn,hs⟩ := Nat.sInf_mem h
  exact ⟨P,hp,hn,by rw [M, ← hs,scale_peak hN]⟩

theorem M_le {n N K : ℕ} (hN : 0 < N) {P : Finset Point}
    (hc : P.card = N) (hn : NoThree (P : Set Point)) :
    M n N K ≤ peak P K ((n:ℝ)/N) := by
  rw [← scale_peak hN]
  have h : sInf (scores n N K) ≤ score n N K P := Nat.sInf_le ⟨P,hc,hn,rfl⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem M_bounds {n N K : ℕ} (hn : 0 < n) (hN : n ≤ N)
    (hk : f n ≤ 2^K) :
    (f n : ℝ) ≤ ((K:ℝ)+1) * M n N K ∧ M n N K ≤ Real.exp 1 * f n := by
  have hp := hn.trans_le hN
  constructor
  · obtain ⟨P,hc,ht,he⟩ := M_attained n K hp
    have h := short_lower ht hn (by omega) hk
    rw [hc] at h
    rw [← he]
    exact h.trans (peak_lower P K _)
  · obtain ⟨P,hc,ht,he⟩ := (full_bounds hn hN).2
    exact (M_le hp hc ht).trans ((peak_upper P K (by positivity)).trans he)

end LowerHalf.Weighted
