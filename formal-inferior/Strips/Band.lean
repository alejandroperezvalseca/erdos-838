import Strips.Staircase
import Strips.Angles
import Grids.Data

/-! A pure split of sufficient gap is separated by a bounded set of tests. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real Erdos838
open scoped Classical EuclideanGeometry

open JSP694.RefProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) (B : Fin RD.q → Bool) (u : ℝ)

def fees (r : Fin RD.q) := wt (absc RD) r RD.band RD.dCost

def board : Board ι (Fin RD.q) where
  A r := if B r then ⌊RD.aBud r / u⌋₊ else 0
  B r := if B r then ⌊RD.cBud r / u⌋₊ else 0
  panel r := staircase (absc RD) (grad RD) (fees RD r) u
  lower r := lower_staircase _ _ (fees RD r) _

def outlay := ∑ r : Fin RD.q, (if B r then (1:ℝ) else 0) * (RD.aBud r + RD.cBud r)

theorem boards_bound (hu : 0 < u) :
    (∑ r, (((board RD B u).A r:ℝ) + ((board RD B u).B r:ℝ))) ≤ outlay RD B / u := by
  rw [outlay,sum_div]
  refine sum_le_sum fun r _ ↦ ?_
  cases hr : B r
  · simp [board,hr]
  · simp only [board,hr,ite_true,one_mul,add_div]
    exact add_le_add (Nat.floor_le (div_nonneg (RD.ha_nn r) hu.le))
      (Nat.floor_le (div_nonneg (RD.hc_nn r) hu.le))

theorem fee_ax (r : Fin RD.q) (S : Finset ι) (h : Descending (absc RD) (grad RD) S) :
    fees RD r S ≤ RD.aBud r := by
  simpa [fees,wt,adj,absc] using! RD.hcap_bud r S (grad_cap RD h)

theorem fee_by (r : Fin RD.q) (S : Finset ι)
    (h : Descending (absc RD) (revF (grad RD)) S) : fees RD r S ≤ RD.cBud r := by
  simpa [fees,wt,adj,absc] using! RD.hcup_bud r S (grad_cup RD h)

theorem cost_nn (i j : ι) (h : absc RD i < absc RD j) : 0 ≤ RD.dCost i j := by
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  exact (mul_pos RD.hδ_pos RD.hL_pos).le.trans (RD.hdCost_ge i j hn)

theorem side_le {b : ℕ} (hu : 0 < u) (hb : RD.b₀*RD.L ≤ (b:ℝ)*u) (r : Fin RD.q) :
    ⌊RD.aBud r/u⌋₊ ≤ b ∧ ⌊RD.cBud r/u⌋₊ ≤ b := by
  have h := (RD.hbud_le r).trans hb
  have aux : ∀ a : ℝ, a ≤ (b:ℝ)*u → ⌊a/u⌋₊ ≤ b := by
    intro a ha
    simpa using Nat.floor_mono ((div_le_iff₀ hu).mpr ha)
  exact ⟨aux _ (by linarith only [h,RD.hc_nn r]),aux _ (by linarith only [h,RD.ha_nn r])⟩

def cX (r : Fin RD.q) (i j : ι) :=
  tick (absc RD) (grad RD) (fees RD r) u i (grad RD i j)

def cY (r : Fin RD.q) (i j : ι) :=
  tick (absc RD) (revF (grad RD)) (fees RD r) u i (-grad RD i j)

theorem cX_bound (hu : 0 < u) (r : Fin RD.q) (i j : ι) :
    cX RD u r i j ≤ ⌊RD.aBud r / u⌋₊ := tick_le hu (fee_ax RD r) i _

theorem cY_bound (hu : 0 < u) (r : Fin RD.q) (i j : ι) :
    cY RD u r i j ≤ ⌊RD.cBud r / u⌋₊ := tick_le hu (fee_by RD r) i _

theorem advance {s : ℕ} (hu : 0 < u) {i j : ι} {r : Fin RD.q}
    (hij : absc RD i < absc RD j) (hr : RD.band i j = r)
    (h : (s:ℝ)*u ≤ RD.dCost i j) :
    cX RD u r i j + s ≤ cX RD u r j i ∧ cY RD u r i j + s ≤ cY RD u r j i := by
  have he : grad RD j i = grad RD i j := rev_slope _ _
  unfold cX cY
  rw [he]
  exact ⟨tick_step hu (absc_inj RD) (grad_between RD) (cost_nn RD) hij hr h,
    tick_step hu (absc_inj RD) (grad_rev_between RD) (cost_nn RD) hij hr h⟩

def Pure (s : ℕ) (r : Fin RD.q) (U V : Finset ι) : Prop :=
  ∀ i ∈ U, ∀ j ∈ V, RD.band i j = r ∧ (s:ℝ)*u ≤ RD.dCost i j

theorem pure_rev {s : ℕ} {r : Fin RD.q} {U V : Finset ι}
    (h : Pure RD u s r U V) : Pure RD u s r V U := by
  intro i hi j hj
  rw [RD.hband_symm, RD.hdCost_symm]
  exact h j hj i hi

theorem band_contact {b s : ℕ} {r : Fin RD.q} {U V : Finset ι}
    (hu : 0 < u) (hb : RD.b₀*RD.L ≤ (b:ℝ)*u) (hr : B r = true)
    (hp : Pure RD u s r U V) :
    ∃ G : ι → Finset Line, (∀ i, (G i).card ≤ arity b) ∧
      Nonempty (Contact (D:=board RD B u) r (absc RD) s (test RD.pos) G U V) := by
  have hside := side_le RD u hu hb r
  have h1 : ∀ i j, cX RD u r i j ≤ b := fun i j ↦ (cX_bound RD u hu r i j).trans hside.1
  have h2 : ∀ i j, cY RD u r i j ≤ b := fun i j ↦ (cY_bound RD u hu r i j).trans hside.2
  obtain ⟨G,hG,hcut⟩ := markers RD.hdx (cX RD u r) (cY RD u r) h1 h2
    (fun i j k h ↦ tick_anti _ _ _ hu i h)
    (fun i j k h ↦ tick_anti _ _ _ hu i (neg_le_neg h))
  refine ⟨G,hG,⟨⟨cX RD u r,cY RD u r,hcut,?_⟩⟩⟩
  intro i j h hij
  have hpair : RD.band i j = r ∧ (s:ℝ)*u ≤ RD.dCost i j := by
    rcases h with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact hp i hi j hj
    exact pure_rev RD u hp i hi j hj
  have had := advance RD u hu hij hpair.1 hpair.2
  refine ⟨had.1,had.2,?_,?_,outside _ _ _ hu i _,⟨grad RD j i,le_rfl,le_rfl⟩⟩
  · simpa only [board,hr,ite_true] using cX_bound RD u hu r j i
  · simpa only [board,hr,ite_true] using cY_bound RD u hu r j i

theorem band_tests {b n s : ℕ} {r : Fin RD.q} {U V : Finset ι}
    (hu : 0 < u) (hb : RD.b₀*RD.L ≤ (b:ℝ)*u) (hr : B r = true)
    (hs : 0 < s) (hdis : Disjoint U V) (hp : Pure RD u s r U V)
    (hU : U.card ≤ 2^n) (hV : V.card ≤ 2^n) :
    ∃ E : Finset Line, E.card ≤ expense (Palette b) (arity b) n ∧
      (board RD B u).Separates (test RD.pos) E s U V := by
  obtain ⟨G,hG,⟨C⟩⟩ := band_contact RD B u hu hb hr hp
  have hside := side_le RD u hu hb r
  exact C.separates hs (absc_inj RD) hdis (by simpa only [board,hr,ite_true] using hside.1)
    (by simpa only [board,hr,ite_true] using hside.2) hG hU hV

end Mesh838.Corridor
