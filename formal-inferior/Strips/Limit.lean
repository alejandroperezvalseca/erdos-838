import Strips.Endgame
import Strips.Select
import Grids.Lower

/-! The limiting lower bound, using the stronger splitting property and the
multiscale entropy of restrictions to corridors. -/
open scoped BigOperators EuclideanGeometry
open Filter Erdos838 EuclideanGeometry
open JSP694.RefProcess JSP694.RefDynamics Mesh838.Corridor.Select

noncomputable section
namespace Mesh838.Corridor

set_option maxHeartbeats 1500000 in
theorem eventually_three_eighths {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, (3:ℝ)/8 ≤ gRate n + 35*δ := by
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
  obtain ⟨M₀,_,L₂,hselect⟩ := exists_strip_thresholds (b₀:=b₀) (Q₀:=Q₀) hg hg'
    hd (by unfold b₀; positivity) (by rw [hQ]; norm_num) hH hd (by linarith)
  let m := ⌈1/δ⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : 1 ≤ δ*(m:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  let a := ⌈4*b₀*m⌉₊
  have ha : 4*b₀*m ≤ (a:ℝ) := Nat.le_ceil _
  obtain ⟨N,hN,hM,hsize⟩ := choose_scale (Palette a) (arity a) (10*m*H)
    (show 0 < δ/m by positivity) (max M₀ (1/δ))
  have hM₀ : M₀ ≤ (N:ℝ) := (le_max_left _ _).trans hM
  have hN' : 1 ≤ δ*(N:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hM)
  have hinf : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hinf.eventually_ge_atTop L₀,hinf.eventually_ge_atTop L₁,
    hinf.eventually_ge_atTop (L₂ N),hinf.eventually_ge_atTop (4/δ)] with n hn h₀ h₁ h₂ h₃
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
    obtain ⟨T,B,hs,hcard,hcard',hpairs,hcomp⟩ :=
      hselect {p // p ∈ S} RD hlarge' N hM₀ (h₂.trans_eq hlen.symm) hg₁ hd₁ hb₁ hq₁ hh₁
    have htests : (((10*m*RD.H*N*capTests a N:ℕ):ℝ)+1)^2 ≤ (2:ℝ)^(δ/m*N) := by
      rw [hh₁]
      exact hsize
    apply finite_strip_bound RD B hd hd' hm hm' hN hN' (by rw [hb₁]; exact ha)
      htests hcheap (h₃.trans_eq hlen.symm) (hq₁.trans hQ) _ hs hcard hcard' hpairs hcomp
    rw [hcost, he] at hD
    rw [hlen]
    exact hD.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (sq_nonneg _)) _)
  · linarith

end Mesh838.Corridor
