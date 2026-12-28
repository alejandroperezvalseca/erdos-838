module
public import Scale.Counting
public import Scale.Sampling

/-! Weighted extension to every larger sample size. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Real

lemma pay (v : ℝ) (hv : 0 ≤ v) : (1+v/2)^2 ≤ exp v := by
  calc
    _ ≤ (exp (v/2))^2 := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact add_one_le_exp _) _
    _ = exp v := by rw [pow_two, ← exp_add]; congr 1; ring

theorem dyadic (P : Finset Point) (hn : NoThree (P : Set Point)) (d : ℕ) :
    ∃ Q : Finset Point, Q.card = 2^d * P.card ∧ NoThree (Q : Set Point) ∧
      ∀ u : ℝ, 0 ≤ u → Z Q (u/2^d) ≤ exp (u-u/2^d) * Z P u := by
  induction d with
  | zero => exact ⟨P,by simp,hn,by simp⟩
  | succ d ih =>
    obtain ⟨R,hr,hrn,hz⟩ := ih
    obtain ⟨Q,hq,hqn,step⟩ := double_step R hrn
    refine ⟨Q,by rw [hq,hr,pow_succ]; ring,hqn,?_⟩
    intro u hu
    have hv : 0 ≤ u/2^(d+1) := by positivity
    have e : 2 * (u/2^(d+1)) = u/2^d := by rw [pow_succ]; field_simp
    calc
      _ ≤ (1+(u/2^(d+1))/2)^2 * Z R (2*(u/2^(d+1))) := step _ hv
      _ ≤ exp (u/2^(d+1)) * (exp (u-u/2^d) * Z P u) := by
        rw [e]
        exact mul_le_mul (pay _ hv) (hz u hu) (Z_nonneg _ (by positivity)) (exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← exp_add]
        have h : u/2^(d+1) + (u-u/2^d) = u-u/2^(d+1) := by linarith
        rw [h]

theorem inherited {Q P : Finset Point} (hn : NoThree (P : Set Point)) (hq : Q ⊆ P) :
    NoThree (Q : Set Point) := fun x hx y hy z hz ↦ hn x (hq hx) y (hq hy) z (hq hz)

theorem extend {P : Finset Point} (hn : NoThree (P : Set Point))
    {N : ℕ} (hP : 0 < P.card) (hN : P.card ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ∃ Q : Finset Point, Q.card = N ∧ NoThree (Q : Set Point) ∧
      Z Q (u*P.card/N) ≤ exp u * Z P u := by
  obtain ⟨R,hr,hrn,hz⟩ := dyadic P hn N
  have large : N ≤ R.card := by
    rw [hr]
    exact (Nat.lt_two_pow_self (n := N)).le.trans (Nat.le_mul_of_pos_right _ hP)
  obtain ⟨Q,hq,hc,hle⟩ := thin_Z (lt_of_lt_of_le hP hN) large
    (by positivity : 0 ≤ u * (P.card:ℝ))
  have hr' : u * (P.card:ℝ) / R.card = u/2^N := by
    have hh : (P.card:ℝ) ≠ 0 := by positivity
    rw [hr,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [hr'] at hle
  refine ⟨Q,hc,inherited hrn hq,hle.trans ((hz u hu).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (sub_le_self _ (by positivity))) (Z_nonneg P hu)

/-- Both directions are finite, with no passage to a limit. -/
theorem full_bounds {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (∀ P : Finset Point, P.card = N → NoThree (P : Set Point) →
      (f n : ℝ) ≤ Z P ((n:ℝ)/N)) ∧
    ∃ P : Finset Point, P.card = N ∧ NoThree (P : Set Point) ∧
      Z P ((n:ℝ)/N) ≤ exp 1 * f n := by
  constructor
  · intro P hc hp
    obtain ⟨Q,hq,hc',hle⟩ := thin_Z hn (hN.trans_eq hc.symm) (Nat.cast_nonneg (α := ℝ) n)
    rw [hc,div_self (by positivity : (n:ℝ) ≠ 0),Z_one] at hle
    have hb : f n ≤ (polygons Q).card :=
      Nat.sInf_le (s := counts n) ⟨Q,hc',inherited hp hq,rfl⟩
    exact le_trans (by exact_mod_cast hb) hle
  · obtain ⟨P,hc,hp,hz⟩ := minimum_attained n
    obtain ⟨Q,hq,hnt,hle⟩ := extend hp (by omega) (by omega : P.card ≤ N) zero_le_one
    rw [one_mul,hc,Z_one,hz] at hle
    exact ⟨Q,hq,hnt,hle⟩

end LowerHalf.Weighted
