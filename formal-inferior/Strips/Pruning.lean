import Strips.Branching
import Strips.Depth
import Grids.Tree

/-! Every sufficiently large subset admits a pure split with the required gap. -/

open scoped BigOperators EuclideanGeometry
open JSP694.FDist JSP694.RefProcess JSP694.RefDynamics JSP694.RefTraj
open JSP694.RandomTreeCore JSP694.RandomTreeTV JSP694.RandomTreeCharge
open JSP694.RandomTreeGood

noncomputable section
namespace Mesh838.Corridor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD : RestrictionData ι) (hL : LargeL RD.H RD.hH RD.L) (B : Fin RD.q → Bool)
  {M ε : ℝ} (hM : 0 < M) (he : 0 < ε)

set_option maxHeartbeats 1700000 in
include hM he in
theorem pure_split {H : ℝ} (hH : 0 < H) (T : Finset ι)
    (hT : (2:ℝ)^((M/RD.L)*H + 18*ε*M) < (T.card : ℝ)) :
    ∀ (tr : RealTree ι) (h : List (RefObs ι)) (cs : List ℝ),
      Chromatic RD cs tr → tr.WF → treeAligned RD hL h cs tr → noBadGoodPairs RD hL B M ε h cs tr →
      (∀ q ∈ leafDistAux tr cs, 0 < q.1 → isGoodLeaf RD hL B M ε q.2 →
        |q.2.charges.sum - (M/RD.L)*Real.logb 2 (Fintype.card ι : ℝ)| ≤ 4*ε*M) →
      (∀ x ∈ T, ∃ q ∈ leafDistAux tr cs, 0 < q.1 ∧ isGoodLeaf RD hL B M ε q.2 ∧ q.2.x = x) →
      ∃ r : Fin RD.q, ∃ U ⊆ T, ∃ V ⊆ T,
        U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U.card + V.card = T.card ∧
          ∀ i ∈ U, ∀ j ∈ V, RD.band i j = r ∧ H ≤ RD.dCost i j := by
  classical
  have hLpos := RD.hL_pos
  have hone : (1:ℝ) ≤ (2:ℝ)^((M/RD.L)*H + 18*ε*M) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have htpos : (1:ℝ) < (T.card:ℝ) := hone.trans_lt hT
  obtain ⟨x₀,hx₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_trans (by norm_num) htpos))
  intro tr
  generalize hn : sizeOf tr = n
  induction n using Nat.strong_induction_on generalizing tr with
  | _ n ih =>
  intro h cs hchro hwf ha hnb hF ht
  by_cases small : ∃ x ∈ T, F_val RD hL h x ≤ H + 6*ε*RD.L
  · exfalso
    apply hT.not_ge
    obtain ⟨x,hx,hv⟩ := small
    obtain ⟨a,ham,hap,hag,hax⟩ := ht x hx
    apply count_heavy (leafDistAux tr cs) _ _ (leafDistAux_nonneg tr cs hwf)
      (leafDistAux_sum_one tr cs hwf).le
    intro y hy
    obtain ⟨b,hbm,hbp,hbg,hby⟩ := ht y hy
    refine ⟨b,hbm,hby,?_⟩
    exact node_heavy RD hL B hM he tr h cs hwf ha hF ham hap hag (hax.symm ▸ hv) hbm hbp hbg
  push Not at small
  cases tr with
  | leaf i s =>
    have hsub : T ⊆ {i} := by
      intro x hx
      obtain ⟨q,hq,_,_,heq⟩ := ht x hx
      simp only [leafDistAux,List.mem_singleton] at hq
      subst q
      exact Finset.mem_singleton.mpr heq.symm
    exact False.elim (htpos.not_ge ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simp)))
  | single o child =>
    have hsm : sizeOf child < n := by rw [← hn]; simp
    cases hchro with
    | single _ ha' =>
      exact ih _ hsm child rfl (o :: h) (0 :: cs) ha' hwf ha hnb hF ht
  | branch band children =>
    obtain ⟨r,hmon,hcolor⟩ : ∃ r : Fin RD.q,
        (∀ ch ∈ children, Chromatic RD (Real.logb 2 (1 / ch.1) :: cs) ch.2.2.2) ∧
          ∀ i j : Fin children.length, i ≠ j →
            ∀ a ∈ leafDistAux children[i].2.2.2 (Real.logb 2 (1 / children[i].1) :: cs),
            ∀ b ∈ leafDistAux children[j].2.2.2 (Real.logb 2 (1 / children[j].1) :: cs),
            0 < children[i].1 * a.1 → 0 < children[j].1 * b.1 → RD.band a.2.x b.2.x = r := by
      cases hchro with
      | branch r h h' => exact ⟨r,h,h'⟩
    rw [treeAligned_branch] at ha
    rw [noBadGoodPairs_branch] at hnb
    have hc := (RealTree.WFList_iff children).mp hwf.1
    let atChild (k : Fin children.length) (x : ι) :=
      ∃ q ∈ leafDistAux children[k].2.2.2 (Real.logb 2 (1 / children[k].1) :: cs),
        0 < children[k].1 * q.1 ∧ isGoodLeaf RD hL B M ε q.2 ∧ q.2.x = x
    have cover : ∀ x ∈ T, ∃ k, atChild k x := by
      intro x hx
      obtain ⟨q,hq,hp,hg,hqx⟩ := ht x hx
      rw [leafDistAux_branch] at hq
      obtain ⟨ch,hch,hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp hch
      subst ch
      obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hq'
      exact ⟨⟨i,hi⟩,a,ham,hp,hg,hqx⟩
    have consistent : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → RD.dCost x y ≤ H →
        ∀ i j, atChild i x → atChild j y → i = j := by
      intro x hx y hy hne hcost i j hi hj
      by_contra hdiff
      obtain ⟨a,ham,hap,hag,hax⟩ := hi
      obtain ⟨b,hbm,hbp,hbg,hby⟩ := hj
      have nb := hnb.2 i j hdiff a ham b hbm hap hbp hag hbg
      rw [hax,hby] at nb
      apply nb
      rcases lt_or_gt_of_ne (RD.hdx _ _ hne) with hlt | hgt
      · exact Or.inl ⟨hlt, by linarith only [small x hx,hcost]⟩
      · rw [RD.hdCost_symm] at hcost
        exact Or.inr ⟨hgt, by linarith only [small y hy,hcost]⟩
    obtain ⟨k,hk⟩ := cover x₀ hx₀
    by_cases together : ∀ x ∈ T, atChild k x
    · have hkm : children[k] ∈ children := List.getElem_mem _
      have hwk := hc _ hkm
      have hkp : 0 < children[k].1 := by
        obtain ⟨a, _, hp, _, _⟩ := hk
        exact lt_of_le_of_ne hwk.1 (fun hz ↦ by rw [← hz, zero_mul] at hp; exact (lt_irrefl _ hp))
      have hsm : sizeOf children[k].2.2.2 < n := by
        rw [← hn]; exact sizeOf_sub_lt_branch band hkm
      refine ih _ hsm children[k].2.2.2 rfl (children[k].2.2.1 :: h)
        (Real.logb 2 (1 / children[k].1) :: cs)
        (hmon _ hkm) hwk.2 (ha _ hkm hkp) (hnb.1 _ hkm hkp) ?_ ?_
      · intro q hq hp hg
        exact hF (children[k].1*q.1,q.2)
          (by
            rw [leafDistAux_branch]
            exact List.mem_flatMap.mpr ⟨children[k],hkm,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
          (mul_pos hkp hp) hg
      · intro x hx
        obtain ⟨q,hq,hp,hg,heq⟩ := together x hx
        exact ⟨q,hq,(mul_pos_iff_of_pos_left hkp).mp hp,hg,heq⟩
    push Not at together
    obtain ⟨y,hy,hny⟩ := together
    let U := T.filter (atChild k)
    let V := T.filter (fun x ↦ ¬ atChild k x)
    refine ⟨r,U,Finset.filter_subset _ _,V,Finset.filter_subset _ _,
      ⟨x₀,Finset.mem_filter.mpr ⟨hx₀,hk⟩⟩,⟨y,Finset.mem_filter.mpr ⟨hy,hny⟩⟩,
      ?_, Finset.card_filter_add_card_filter_not _, ?_⟩
    · exact Finset.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_filter.mp hx').2
        (Finset.mem_filter.mp hx).2
    intro x hx z hz
    obtain ⟨hx,hkx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hz,hnz⟩ := Finset.mem_filter.mp hz
    obtain ⟨j,hj⟩ := cover z hz
    have hne : k ≠ j := by rintro rfl; exact hnz hj
    have hxz : x ≠ z := by rintro rfl; exact hnz hkx
    refine ⟨?_, le_of_not_gt (fun h ↦ hne (consistent _ hx _ hz hxz h.le _ _ hkx hj))⟩
    obtain ⟨a,ha,ha',_,ea⟩ := hkx
    obtain ⟨b,hb,hb',_,eb⟩ := hj
    rw [← ea, ← eb]
    exact hcolor k j hne a ha b hb ha' hb'

end Mesh838.Corridor
