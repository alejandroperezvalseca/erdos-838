import Masks.Bill
import LowerHalf.Statement

/-! A bound strictly smaller than 0.479, including roundoff. -/
namespace LowerHalf.Masks
open Finset Filter
noncomputable section

lemma step_sum (n a h : ℕ) (ha : a ≤ n) :
    (∑ i : Fin n, if i.val < a then 0 else h) = (n-a)*h := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then 0 else h)]
  have he : ∀ b : ℕ, (∑ i ∈ range (a+b), if i < a then 0 else h) = b*h := by
    intro b
    rw [sum_range_add]
    have h₁ : ∑ i ∈ range a, (if i < a then 0 else h) = 0 := by
      exact sum_eq_zero (fun i hi => ite_eq_left (mem_range.mp hi))
    have h₂ : ∑ i ∈ range b, (if a+i < a then 0 else h) = b*h := by
      simp [Nat.not_lt.mpr (Nat.le_add_right a _)]
    rw [h₁,h₂,zero_add]
  simpa only [Nat.add_sub_of_le ha] using he (n-a)

lemma positions (t : ℕ) :
    2*(∑ i : PairId t, pos i) + 21*t = 525*t*t := by
  have he (i : PairId t) : pos i =
      i.val + (if i.val < 16*t then 0 else 8*t) + (if i.val < 20*t then 0 else 2*t) := by
    unfold pos; split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_add_distrib,
      step_sum (21*t) (16*t) (8*t) (by omega), step_sum (21*t) (20*t) (2*t) (by omega),
      show 21*t-16*t = 5*t by omega, show 21*t-20*t = t by omega]
  linarith only [Calendar.staircase (21*t)]

lemma sum_W (t : ℕ) : 2*(∑ i : PairId t, W i) = bBits*(819*t*t+21*t) := by
  have h (i : PairId t) : W i + bBits*pos i = 32*t*bBits := by
    have := pos_le i
    unfold W size sndBit late bBits
    omega
  have he : (∑ i : PairId t, W i) + bBits*(∑ i : PairId t, pos i) = 21*t*(32*t*bBits) := by
    rw [mul_sum,← sum_add_distrib,sum_congr rfl (fun i _ => h i),sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  have hp := congrArg (fun x => bBits*x) (positions t)
  linarith only [he,hp]

lemma sum_T (t : ℕ) : 2*(∑ i : Fin t, T i) = bBits*(t*t+t) := by
  have h (i : Fin t) : T i + bBits*i.val = t*bBits := by
    unfold T size endBit last bBits
    omega
  have he := Calendar.progression T bBits (t*bBits) h
  linarith only [he]

theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    10000 * total (t+1) ≤ 4789 * size t ^ 2 := by
  have h₁ := sum_W (t+1)
  have h₂ := sum_T (t+1)
  have h₃ := total_le (t+1)
  have h₄ := Nat.mul_le_mul_right t ht
  simp only [size, bBits, gBits, span, bWidth, gWidth] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄,ht]

theorem integer_upper {n : ℕ} (hn : size 1000000 ≤ Nat.log 2 n) :
    (f n)^10000 ≤ 2^(4789 * (Nat.log 2 n)^2) := by
  let t := Nat.log 2 n / size 1
  have ht : 1000000 ≤ t := by unfold size bBits at hn; unfold t size bBits; omega
  have hl : size t ≤ Nat.log 2 n := by unfold t size bBits; omega
  have hsize : Nat.log 2 n + 1 ≤ size (t+1) := by unfold t size bBits; omega
  have hu : n ≤ 2^(size (t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) hsize)
  obtain ⟨P,hP,hg,hh⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (hu.trans_eq hP.symm)
  exact combine ((Nat.sInf_le hz).trans (hz'.trans hh)) ((margin t ht).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (4789:ℝ)/10000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (size 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 10000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- If the coefficient exists, its binary value is at most 0.4789. -/
theorem coefficient {c : ℝ} (h : Tendsto ratio atTop (nhds c)) :
    c ≤ (4789:ℝ)/10000 := by
  by_contra! hgt
  have hg := (tendsto_order.mp h).1 _ hgt
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf.Masks
