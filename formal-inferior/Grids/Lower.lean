import Grids.Bound
import Grids.Parameters
import Grids.Selection
import JSP694.BandsData

/-! No assumption that the normalized minimum converges is needed here.
The restriction data and the random tree are those of HHKK, formalized
by Qin Zhao. See upstream/NOTICE. -/

open scoped BigOperators EuclideanGeometry
open Filter Erdos838 EuclideanGeometry
open JSP694.RefProcess JSP694.RefDynamics Mesh838.Selection

noncomputable section
namespace Mesh838

def gRate (n : ℕ) : ℝ := Real.logb 2 (g n : ℝ) / (Real.logb 2 (n : ℝ))^2

theorem minimize {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ IsDistinctX P ∧
      Real.logb 2 (capCount P : ℝ) + Real.logb 2 (cupCount P : ℝ) =
      gRate n * (Real.logb 2 (n:ℝ))^2 := by
  obtain ⟨P,hP,hnt,hdx,hg⟩ := Nat.sInf_mem (g_adm_nonempty n)
  refine ⟨P,hP,hnt,hdx,?_⟩
  have hp : P.Nonempty := Finset.card_pos.mp (by omega)
  have hc : (0:ℝ) < capCount P := by exact_mod_cast one_le_capCount hp
  have hu : (0:ℝ) < cupCount P := by exact_mod_cast one_le_cupCount hp
  have hl : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n from hn))
  unfold gRate
  rw [← Real.logb_mul hc.ne' hu.ne', ← Nat.cast_mul, hg, div_mul_cancel₀ _ (sq_pos_of_pos hl).ne']
  rfl

set_option maxHeartbeats 1500000 in
theorem eventually_lower {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, (63:ℝ)/212 ≤ gRate n + 35*δ := by
  obtain ⟨b,hb,hwidth⟩ := choose_width hd hd'
  have hb' : 0 < b := by linarith
  let γ := 1-2*δ
  let b₀ := b+δ+1
  let Q₀ : ℝ := max (4/b+2) (max 4 2)
  let H : ℕ := max 2 (2 ^ (⌈b₀/δ⌉₊+1))
  have hg : 0 < γ := by dsimp [γ]; linarith
  have hg' : γ ≤ 1 := by dsimp [γ]; linarith
  have hQ : Q₀ = 4 := by
    have hu : 4/b ≤ 2 := (div_le_iff₀ hb').mpr (by linarith)
    exact (max_eq_right (by rw [max_eq_left (by norm_num : (2:ℝ) ≤ 4)]; linarith)).trans
      (max_eq_left (by norm_num))
  have hH : 2 ≤ H := le_max_left _ _
  obtain ⟨L₀,_,hbands⟩ := exists_restriction_data (M₀ := 4) (by norm_num)
    hd hd' hb hg hwidth
  obtain ⟨L₁,_,hlarge⟩ := exists_largeL H hH
  obtain ⟨M₀,_,L₂,hselect⟩ := exists_mesh_thresholds (b₀:=b₀) (Q₀:=Q₀) hg hg'
    hd (by unfold b₀; positivity) (by rw [hQ]; norm_num) hH hd (by linarith)
  let M := max M₀ (5/δ)
  have hinf : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hinf.eventually_ge_atTop L₀,hinf.eventually_ge_atTop L₁,
    hinf.eventually_ge_atTop (L₂ M),hinf.eventually_ge_atTop (4/δ)] with n hn h₀ h₁ h₂ h₃
  by_cases hcheap : gRate n ≤ 4
  · obtain ⟨P,hP,hnt,hdx,hcost⟩ := minimize hn
    have he : Real.logb 2 (P.card : ℝ) = Real.logb 2 (n : ℝ) := by rw [hP]
    obtain ⟨S,_,hne,hdata⟩ := hbands P hdx hnt (by rwa [he])
      (by rw [he,hcost]; exact mul_le_mul_of_nonneg_right hcheap (sq_nonneg _))
    let _ : Nonempty {p // p ∈ S} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    obtain ⟨RD,_,hl,hg₁,hd₁,hb₁,hq₁,hh₁,hD⟩ := hdata
    have hlen := hl.trans he
    have hlarge' : LargeL RD.H RD.hH RD.L := by
      have transfer : ∀ a : ℕ, ∀ h : 2 ≤ a, a = H → LargeL a h RD.L := by
        rintro _ _ rfl
        exact hlarge (h₁.trans_eq hlen.symm)
      exact transfer RD.H RD.hH hh₁
    obtain ⟨T,B,hs,hcard,_,hpairs,hcomp⟩ :=
      hselect {p // p ∈ S} RD hlarge' M (le_max_left _ _) (h₂.trans_eq hlen.symm) hg₁ hd₁ hb₁ hq₁ hh₁
    apply finite_bound RD hd (le_max_right M₀ _) (h₃.trans_eq hlen.symm) (hq₁.trans hQ) _
      T B hs hcard hpairs hcomp
    rw [hcost, he] at hD
    rw [hlen]
    exact hD.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (sq_nonneg _)) _)
  · linarith

end Mesh838
