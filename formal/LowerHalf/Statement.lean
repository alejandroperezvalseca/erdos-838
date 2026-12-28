import LowerHalf.Arithmetic
import Mathlib.Data.Nat.Log

/-! The ordinary, unrestricted, planar Erdős–Hammer minimum. -/
namespace LowerHalf
open Finset Filter
noncomputable section

/-- Nonvanishing determinant, with no restriction on the abscissae. -/
def NoThree (S : Set Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
    (y.2-x.2)*(z.1-y.1) ≠ (z.2-y.2)*(y.1-x.1)

theorem General.noThree {S : Set Point} (g : General S) : NoThree S := by
  have aux : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → y.1 < z.1 →
      (y.2-x.2)*(z.1-y.1) ≠ (z.2-y.2)*(y.1-x.1) := by
    intro x hx y hy z hz hxy hyz hh
    exact g.2 x hx y hy z hz hxy hyz
      ((div_eq_div_iff (sub_ne_zero.mpr hxy.ne.symm) (sub_ne_zero.mpr hyz.ne.symm)).mpr hh)
  intro x hx y hy z hz hxy hyz hxz h
  have a : x.1 ≠ y.1 := fun e => hxy (g.1 hx hy e)
  have b : y.1 ≠ z.1 := fun e => hyz (g.1 hy hz e)
  have c : x.1 ≠ z.1 := fun e => hxz (g.1 hx hz e)
  rcases lt_or_gt_of_ne a with a | a
  · rcases lt_or_gt_of_ne b with b | b
    · exact aux x hx y hy z hz a b h
    · rcases lt_or_gt_of_ne c with c | c
      · exact aux x hx z hz y hy c b (by linarith)
      · exact aux z hz x hx y hy c a (by linarith)
  · rcases lt_or_gt_of_ne c with c | c
    · exact aux y hy x hx z hz a c (by linarith)
    · rcases lt_or_gt_of_ne b with b | b
      · exact aux y hy z hz x hx b c (by linarith)
      · exact aux z hz y hy x hx b a (by linarith)

/-- Minimum number of subsets in convex position on n points in general position. -/
def counts (n : ℕ) : Set ℕ :=
  {z | ∃ P : Finset Point, #P = n ∧ NoThree (P : Set Point) ∧ #(polygons P) = z}

def f (n : ℕ) : ℕ := sInf (counts n)

/-- Ratio of the binary logarithm of f to the squared binary logarithm of n. -/
def ratio (n : ℕ) : ℝ := Real.log (f n) * Real.log 2 / (Real.log n)^2

lemma count_subset {n : ℕ} (P : Finset Point) (g : General (P : Set Point)) (h : n ≤ #P) :
    ∃ z ∈ counts n, z ≤ #(polygons P) := by
  obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq h
  have hno : NoThree (Q : Set Point) :=
    fun x hx y hy z hz => g.noThree x (hq hx) y (hq hy) z (hq hz)
  exact ⟨_,⟨Q,hc,hno,rfl⟩,card_le_card (polygons_mono hq)⟩

namespace Calendar

theorem sizes (n : ℕ) : ∃ t, L t ≤ Nat.log 2 n ∧ Nat.log 2 n < L (t+1) ∧ n ≤ 2^(L (t+1)) := by
  let t := Nat.log 2 n / L 1
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold t L M G
    omega
  · unfold t L M G; omega
  · have h : Nat.log 2 n + 1 ≤ L (t+1) := by unfold t L M G; omega
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) h)

theorem count_le (n : ℕ) : ∃ t, L t ≤ Nat.log 2 n ∧ Nat.log 2 n < L (t+1) ∧ (counts n).Nonempty ∧
    f n ≤ 2^(total (t+1)) := by
  obtain ⟨t,h₁,h₃,h₂⟩ := sizes n
  obtain ⟨P,hP,hg,hu⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (h₂.trans_eq hP.symm)
  exact ⟨t,h₁,h₃,⟨z,hz⟩,(Nat.sInf_le hz).trans (hz'.trans hu)⟩

end Calendar

open Calendar

theorem minimum_attained (n : ℕ) : f n ∈ counts n := by
  obtain ⟨_,_,_,hne,_⟩ := count_le n
  exact Nat.sInf_mem hne

theorem f_pos (n : ℕ) : 0 < f n := by
  obtain ⟨P,_,_,hp⟩ := minimum_attained n
  classical
  rw [← hp,card_pos]
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Extreme]⟩⟩

lemma combine {c A e k : ℕ} (h : c ≤ 2^A) (hk : k*A ≤ e) : c^k ≤ 2^e := by
  apply (Nat.pow_le_pow_left h k).trans
  rw [← pow_mul, Nat.mul_comm A]
  exact Nat.pow_le_pow_right (by decide) hk

/-- Finite integer bound, valid for every sufficiently large n. -/
theorem integer_upper {n : ℕ} (hn : L 1000000 ≤ Nat.log 2 n) :
    (f n)^100000 ≤ 2^(49999 * (Nat.log 2 n)^2) := by
  obtain ⟨t,hl,hu,_,h⟩ := count_le n
  have ht : 1000000 ≤ t := by
    unfold L M G at hn hu
    omega
  exact combine h ((margin t ht).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))



lemma log_integer {n z r k : ℕ} (hn : 1 < n) (hz : 0 < z) (hk : 0 < k)
    (h : z^k ≤ 2^(r*(Nat.log 2 n)^2)) :
    Real.log z * Real.log 2 / (Real.log n)^2 ≤ (r : ℝ) / k := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have h₁ : (z : ℝ)^k ≤ 2^(r*(Nat.log 2 n)^2) := by exact_mod_cast h
  have h₂ : (2 : ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow] at he
  have hs := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at hs
  have ht := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ha := Real.log_pos hn'
  have hu := mul_le_mul_of_nonneg_right he ht.le
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (show (0:ℝ) ≤ r by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu,hv]

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (49999:ℝ)/100000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (L 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 100000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- In particular, the coefficient 1/2 is impossible. -/
theorem not_half : ¬ Tendsto ratio atTop (nhds ((1:ℝ)/2)) := by
  intro h
  have hg := (tendsto_order.mp h).1 ((49999:ℝ)/100000) (by norm_num)
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf
