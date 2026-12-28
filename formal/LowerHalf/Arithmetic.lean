import LowerHalf.Budget

/-! Exact accounting and the strict improvement in the quadratic coefficient. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section

lemma staircase (n : ℕ) :
    (∑ i : Fin n, i.val) * 2 + n = n*n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id_mul_two]
  cases n
  · rfl
  · rw [Nat.succ_sub_one]; ring

lemma progression {n : ℕ} (u : Fin n → ℕ) (a z : ℕ) (h : ∀ i, u i + a*i.val = z) :
    2 * (∑ i, u i) + a*n*n = 2*n*z + a*n := by
  have he : (∑ i, u i) + a*(∑ i : Fin n, i.val) = n*z := by
    rw [mul_sum, ← sum_add_distrib, sum_congr rfl (fun i _ => h i), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
  have hh := congrArg (fun x => a*x) (staircase n)
  linarith only [he, hh]

lemma ordinary_front (t : ℕ) :
    2 * (∑ i : Front t, HF i) + G * F t * F t = 2 * F t * (17999*M t) + G*F t := by
  apply progression
  intro i
  have := i.isLt
  unfold HF L startF
  unfold F at this
  unfold M G
  omega

lemma ordinary_after (t : ℕ) :
    2 * (∑ i : After t, HA i) + G * A t * A t = 2 * A t * (1000*M t) + G*A t := by
  apply progression
  intro i
  have := i.isLt
  unfold HA L startA
  unfold A at this
  unfold M G
  omega

lemma paired (t : ℕ) :
    2 * (∑ i : Mark t, W i) + 188*M t*M t = 2*M t*(1188*M t) + 188*M t := by
  apply progression
  intro i
  unfold W L startL
  omega

/-- Rounding up N to the next admissible power of two is included in this bound. -/
theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    100000 * total (t+1) ≤ 49999 * L t ^ 2 := by
  have h₁ := ordinary_front (t+1)
  have h₂ := ordinary_after (t+1)
  have h₃ := paired (t+1)
  have h₄ := total_le (t+1)
  have h₅ := Nat.mul_le_mul_right t ht
  simp only [L, D, M, F, A, G] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,ht]

end
end LowerHalf.Calendar
