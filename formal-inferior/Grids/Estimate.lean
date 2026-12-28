module
public import Grids.Projection

@[expose] public section
/-! Final scale choice, with all losses displayed. -/
noncomputable section
namespace Mesh838

theorem budget_loss {L M δ c q D D' : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (hbig : 4/δ ≤ L) (hq : q ≤ 4 * L)
    (hD : D ≤ (c+δ)*L^2 + q*(δ*L+4))
    (hD' : D' ≤ (M/L)*D + δ*M*L) :
    D' ≤ (c+10*δ)*M*L := by
  have ha : 4 ≤ δ*L := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hbig
  have hb : q*(δ*L+4) ≤ 4*L*(2*δ*L) :=
    mul_le_mul hq (by linarith only [ha]) (by positivity) (by positivity)
  have hc : D ≤ (c+9*δ)*L^2 := by linarith only [hD,hb]
  calc
    D' ≤ (M/L)*D + δ*M*L := hD'
    _ ≤ (M/L)*((c+9*δ)*L^2) + δ*M*L := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hc (by positivity)) _
    _ = _ := by field_simp; ring

theorem mesh_loss {L M δ D' : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (hbig : 5/δ ≤ M)
    (hD' : ((1-2*δ-4*δ)*M-1-4-18*δ*M-53/63*(M/L)*(63/106*L))*(63/106*L) ≤ D') :
    (63/212-25*δ)*M*L ≤ D' := by
  have ha : 5 ≤ M * δ := (div_le_iff₀ hδ).mp hbig
  have hb : 53/63*(M/L)*(63/106*L) = M/2 := by field_simp; ring
  rw [hb] at hD'
  have hc : (1/2-25*δ)*M ≤ (1-2*δ-4*δ)*M-1-4-18*δ*M-M/2 := by linarith only [ha]
  have hd := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 63/106*L)).trans hD'
  linarith only [hd, mul_pos (mul_pos hδ hM) hL]

theorem compare_losses {L M δ c q D D' : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (hbig : 4/δ ≤ L) (hm : 5/δ ≤ M) (hq : q ≤ 4 * L)
    (hD : D ≤ (c+δ)*L^2 + q*(δ*L+4))
    (hS : D' ≤ (M/L)*D + δ*M*L)
    (hT : ((1-2*δ-4*δ)*M-1-4-18*δ*M-53/63*(M/L)*(63/106*L))*(63/106*L) ≤ D') :
    (63:ℝ)/212 ≤ c+35*δ := by
  have h := (mesh_loss hL hM hδ hm hT).trans (budget_loss hL hM hδ hbig hq hD hS)
  have ht := le_of_mul_le_mul_right (le_of_mul_le_mul_right h hL) hM
  linarith only [ht]

end Mesh838
