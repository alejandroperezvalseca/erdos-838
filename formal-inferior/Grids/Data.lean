import JSP694.RefProcess
import Grids.Glue

/-! Recover the separated decreasing sets directly from the band budgets
in the restriction data. No extra geometric data from the choice of bands
are required. -/

open scoped EuclideanGeometry
open Erdos838 JSP694.RefProcess

noncomputable section
namespace Mesh838

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD : RestrictionData ι)

def absc (i : ι) := RD.pos i 0
def grad (i j : ι) := slope (RD.pos i) (RD.pos j)

theorem absc_inj : Function.Injective (absc RD) := by
  intro i j h
  by_contra he
  exact RD.hdx i j he h

theorem grad_ne {i j k : ι} (hij : absc RD i < absc RD j)
    (hjk : absc RD j < absc RD k) : grad RD j k ≠ grad RD i j := by
  intro he
  have hz : orient (RD.pos i) (RD.pos j) (RD.pos k) = 0 := by
    unfold grad at he
    rw [orient_eq_mul_slope_sub hij hjk,he,sub_self,mul_zero]
  have hp : ∀ a b, absc RD a < absc RD b → RD.pos a ≠ RD.pos b :=
    fun a b h e ↦ h.ne (congrArg (fun z : ℝ² ↦ z 0) e)
  exact RD.hnt ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩
    (hp i j hij) (hp j k hjk) (hp i k (hij.trans hjk)) (collinear_of_orient_eq_zero hz)

theorem grad_between : Between (absc RD) (grad RD) := by
  intro i j k hij hjk h
  have ht := lt_of_le_of_ne h (grad_ne RD hij hjk)
  have ho := (orient_lt_zero_iff_slope_lt (p:=RD.pos i) (q:=RD.pos j) (r:=RD.pos k)
    hij hjk).mpr ht
  have hm := slope_between_of_orient_lt_zero hij hjk ho
  exact ⟨hm.1, hm.2, ht⟩

theorem grad_rev_between : Between (absc RD) (revF (grad RD)) := by
  intro i j k hij hjk h
  have ht := lt_of_le_of_ne (neg_le_neg_iff.mp h) (grad_ne RD hij hjk).symm
  have ho := (orient_pos_iff_slope_lt (p:=RD.pos i) (q:=RD.pos j) (r:=RD.pos k)
    hij hjk).mpr ht
  have hm := slope_between_of_orient_pos hij hjk ho
  exact ⟨neg_lt_neg hm.2, neg_lt_neg hm.1, neg_lt_neg ht⟩

theorem grad_cap {S : Finset ι} (h : Descending (absc RD) (grad RD) S) :
    IsCap (S.image RD.pos) := by
  intro p hp q hq r hr hpq hqr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
  exact (orient_lt_zero_iff_slope_lt hpq hqr).mpr (h i hi j hj k hk hpq hqr)

theorem grad_cup {S : Finset ι}
    (h : Descending (absc RD) (revF (grad RD)) S) :
    IsCup (S.image RD.pos) := by
  intro p hp q hq r hr hpq hqr
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
  exact (orient_pos_iff_slope_lt hpq hqr).mpr (neg_lt_neg_iff.mp (h i hi j hj k hk hpq hqr))

theorem selected_bound (P : Finset ι) (B : Fin RD.q → Bool)
    (hB : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → B (RD.band i j) = true)
    {p w b u : ℝ} (hbu : Budget P RD.dCost p w)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hn : (2:ℝ)^b ≤ (P.card:ℝ)) (hu : 0 < u) :
    (b-4-w-53/63*p*u)*u ≤
      ∑ r : Fin RD.q, (if B r = true then (1:ℝ) else 0) * (RD.aBud r + RD.cBud r) := by
  classical
  let a := fun r ↦ (if B r = true then (1:ℝ) else 0) * RD.aBud r
  let c := fun r ↦ (if B r = true then (1:ℝ) else 0) * RD.cBud r
  have hd : ∀ i j, absc RD i < absc RD j → 0 ≤ RD.dCost i j := by
    intro i j hij
    have hn' : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    exact (mul_pos RD.hδ_pos RD.hL_pos).le.trans (RD.hdCost_ge _ _ hn')
  have ha : ∀ r, 0 ≤ a r := by
    intro r; exact mul_nonneg (by split <;> norm_num) (RD.ha_nn _)
  have hc : ∀ r, 0 ≤ c r := by
    intro r; exact mul_nonneg (by split <;> norm_num) (RD.hc_nn _)
  have h1 : ∀ r, B r = true → ∀ S, Descending (absc RD) (grad RD) S →
      wt (absc RD) r RD.band RD.dCost S ≤ a r := by
    intro r hr S hs
    simpa [a,hr,wt,adj,absc] using RD.hcap_bud r S (grad_cap RD hs)
  have h2 : ∀ r, B r = true → ∀ S, Descending (absc RD) (revF (grad RD)) S →
      wt (absc RD) r RD.band RD.dCost S ≤ c r := by
    intro r hr S hs
    simpa [c,hr,wt,adj,absc] using RD.hcup_bud r S (grad_cup RD hs)
  have hres := selected_entropy (absc_inj RD) (grad_between RD) (grad_rev_between RD)
    hd ha hc h1 h2 RD.hdCost_symm hB hbu hp hw (mul_pos RD.hδ_pos RD.hL_pos)
    (fun i _ j _ hne ↦ RD.hdCost_ge i j hne) hn hu
  simpa only [a,c,mul_add] using hres

end Mesh838
