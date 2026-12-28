import Four.Bill
import LowerHalf.Statement

/-! The sum of the four rounds and the 0.4698 estimate. -/
namespace LowerHalf.Four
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

lemma volume_sum (t : ℕ) :
    2*(∑ i : Idx t, volume i) = 3224374275*t*t+33825*t := by
  have he (i : Idx t) : volume i =
      i.val + (1+t) + (if i.val < t then 0 else 30*t) +
      (if i.val < 33*t then 0 else 960*t) + (if i.val < 1057*t then 0 else 30720*t) := by
    unfold volume; split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,
      step_sum (33825*t) t (30*t) (by omega),
      step_sum (33825*t) (33*t) (960*t) (by omega),
      step_sum (33825*t) (1057*t) (30720*t) (by omega),
      show 33825*t-t = 33824*t by omega, show 33825*t-33*t = 33792*t by omega,
      show 33825*t-1057*t = 32768*t by omega, sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  linarith only [Calendar.staircase (33825*t)]

theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    5000 * total (t+1) ≤ 2349 * size t ^ 2 := by
  have h₁ := volume_sum (t+1)
  have h₂ := total_le (t+1)
  have h₃ := Nat.mul_le_mul_right t ht
  simp only [size, factorSum, limit, unit] at h₂ ⊢
  linarith only [h₁,h₂,h₃,ht]

theorem integer_upper {n : ℕ} (hn : size 1000000 ≤ Nat.log 2 n) :
    (f n)^5000 ≤ 2^(2349 * (Nat.log 2 n)^2) := by
  let t := Nat.log 2 n / size 1
  have ht : 1000000 ≤ t := by unfold size unit at hn; unfold t size unit; omega
  have hl : size t ≤ Nat.log 2 n := by unfold t size unit; omega
  have hsize : Nat.log 2 n + 1 ≤ size (t+1) := by unfold t size unit; omega
  have hu : n ≤ 2^(size (t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) hsize)
  obtain ⟨P,hP,hg,hh⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (hu.trans_eq hP.symm)
  exact combine ((Nat.sInf_le hz).trans (hz'.trans hh)) ((margin t ht).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (2349:ℝ)/5000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (size 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 5000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- If the coefficient exists, its binary value is at most 0.4698. -/
theorem coefficient {c : ℝ} (h : Tendsto ratio atTop (nhds c)) :
    c ≤ (2349:ℝ)/5000 := by
  by_contra! hgt
  have hg := (tendsto_order.mp h).1 _ hgt
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf.Four
