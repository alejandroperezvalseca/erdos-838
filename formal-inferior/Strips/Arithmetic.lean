module
public import Strips.Multiscale

@[expose] public section
/-! Take the coarsest spacing to be three quarters of L. Keep the error explicit. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

def stepSize (L : ℝ) (m : ℕ) := 3*L/(4*(m:ℝ))

theorem stepSize_pos {L : ℝ} {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    0 < stepSize L m := by
  unfold stepSize
  positivity

theorem cost_upper {m : ℕ} {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (hm : 0 < m) (hm' : 1 ≤ δ*m) :
    cost (18*δ*M) (M/L*stepSize L m) (δ/m*M) m ≤
      (1/2+20*δ)*M*(m:ℝ)^2 := by
  have hm0 : 0 < (m:ℝ) := by positivity
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 : M/L*stepSize L m *
      ((2/3)*(m:ℝ)^3 + (m:ℝ)^2/2 - (m:ℝ)/6) =
      (1/2)*M*(m:ℝ)^2+(3/8)*M*m-M/8 := by
    unfold stepSize
    field_simp
    ring
  have h2 : (δ/m*M)*(m:ℝ)*(m+1)*(2*m+1)/6 = δ*M*(m+1)*(2*m+1)/6 := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ M*(m:ℝ))
  have h4 : δ*M*((m:ℝ)+1)*(2*m+1)/6 ≤ δ*M*(m:ℝ)^2 := by
    have h5 : ((m:ℝ)+1)*(2*m+1) ≤ 6*(m:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hm1 hm0.le]
    linarith only [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ δ*M)]
  unfold cost
  rw [h1,h2]
  linarith only [h3,h4,hM, mul_pos hM hm0]

theorem normalized_loss {m : ℕ} {L M δ D' q c : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (hm : 0 < m) (hm' : 1 ≤ δ*m) (hM' : 1 ≤ δ*M)
    (hq : (1-2*δ-4*δ)*M-1 ≤ q)
    (hprice : (m:ℝ)^2*q - cost (18*δ*M) (M/L*stepSize L m) (δ/m*M) m ≤
       (m:ℝ)*(D'/stepSize L m))
    (hD : D' ≤ (c+10*δ)*M*L) :
    (3:ℝ)/8 ≤ c+35*δ := by
  have hq' : (1-7*δ)*M ≤ q := by linarith
  have hm0 : 0 < (m:ℝ) := by positivity
  have hu := stepSize_pos hL hm
  have h1 : (1/2-27*δ)*M*(m:ℝ)^2 ≤ (m:ℝ)*(D'/stepSize L m) := by
    linarith only [hprice, cost_upper hL hM hδ hm hm',
      mul_le_mul_of_nonneg_left hq' (sq_nonneg (m:ℝ))]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hD hu.le) hm0.le)
  have he : (m:ℝ)*((c+10*δ)*M*L/stepSize L m) =
      (4/3)*(c+10*δ)*M*(m:ℝ)^2 := by
    unfold stepSize
    field_simp
  rw [he] at h2
  have h3 := le_of_mul_le_mul_right (le_of_mul_le_mul_right h2 (sq_pos_of_pos hm0)) hM
  linarith only [h3,hδ]

theorem outlay_bound {m : ℕ} {L M δ D' c : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hδ : δ ≤ 1/4) (hm : 0 < m)
    (hD : D' ≤ (c+10*δ)*M*L) (hc : c ≤ 4) :
    D'/stepSize L m ≤ 10*(m:ℝ)*M := by
  rw [div_le_iff₀ (stepSize_pos hL hm)]
  have he : 10*(m:ℝ)*M*stepSize L m = 15/2*M*L := by
    unfold stepSize
    field_simp
    ring
  rw [he]
  have h : c+10*δ ≤ 15/2 := by linarith
  exact hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hM.le) hL.le)

theorem side_choice {m b : ℕ} {L b₀ : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hb : 4*b₀*m ≤ (b:ℝ)) :
    b₀*L ≤ (b:ℝ)*stepSize L m := by
  have hm0 : 0 < (m:ℝ) := by positivity
  unfold stepSize
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb hL.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) hL.le]

end Mesh838.Corridor
