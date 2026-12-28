import JSP694.RandomTreeGood
import Grids.Split

/-! A connected-component strengthening of the degree estimate of
Howe, Huffman, Kohlmeyer and Kruer. The input definitions and tree lemmas are
from Qin Zhao's JSP694 formalization, at the revision in the build script. -/

open scoped BigOperators EuclideanGeometry
open JSP694.FDist JSP694.RefProcess JSP694.RefDynamics JSP694.RefTraj
open JSP694.RandomTreeCore JSP694.RandomTreeTV JSP694.RandomTreeCharge
open JSP694.RandomTreeGood

noncomputable section
namespace Mesh838

variable {ι : Type*}

theorem count_heavy (l : List (ℝ × LeafPath ι)) (T : Finset ι) (b : ℝ)
    (hn : ∀ q ∈ l, 0 ≤ q.1) (hs : (l.map Prod.fst).sum ≤ 1)
    (hm : ∀ i ∈ T, ∃ q ∈ l, q.2.x = i ∧ (2:ℝ)^(-b) ≤ q.1) :
    (T.card : ℝ) ≤ (2:ℝ)^b := by
  classical
  let w := (2:ℝ)^(-b)
  let heavy (q : ℝ × LeafPath ι) := decide (w ≤ q.1)
  have hc : T ⊆ ((l.filter heavy).map fun q ↦ q.2.x).toFinset := by
    intro i hi
    obtain ⟨q,hq,he,hp⟩ := hm i hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,
      List.mem_filter.mpr ⟨hq,decide_eq_true hp⟩,he⟩)
  have hcard : T.card ≤ (l.filter heavy).length :=
    (Finset.card_le_card hc).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))
  have hsum : ∀ m : List (ℝ × LeafPath ι), (∀ q ∈ m, 0 ≤ q.1) →
      ((m.filter heavy).length:ℝ)*w ≤ (m.map Prod.fst).sum := by
    intro m; induction m with
    | nil => simp
    | cons hd tl ih =>
      intro hh
      have htl := ih fun q hq ↦ hh q (by simp [hq])
      have hhd := hh hd (by simp)
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      split
      next h =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        have hle : w ≤ hd.1 := of_decide_eq_true h
        linarith
      · linarith
  have hw : (T.card:ℝ)*w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (by dsimp only [w]; positivity)).trans ((hsum l hn).trans hs)
  rw [show w = ((2:ℝ)^b)⁻¹ from Real.rpow_neg (by norm_num) _, ← div_eq_mul_inv] at hw
  simpa using (div_le_iff₀ (by positivity : 0 < (2:ℝ)^b)).mp hw

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (RD : RestrictionData ι) (hL : LargeL RD.H RD.hH RD.L) (B : Fin RD.q → Bool)
  {M ε : ℝ} (hM : 0 < M) (he : 0 < ε)

/- The total charges of good leaves differ by at most eight error units. At a
node where one remaining reference cost is small, every good descendant is
therefore heavy under the conditional law of that node. -/
include hM he in
theorem node_heavy (tr : RealTree ι) (h : List (RefObs ι)) (cs : List ℝ)
    (hwf : tr.WF) (ha : treeAligned RD hL h cs tr)
    (hF : ∀ q ∈ leafDistAux tr cs, 0 < q.1 → isGoodLeaf RD hL B M ε q.2 →
        |q.2.charges.sum - (M / RD.L) * Real.logb 2 (Fintype.card ι : ℝ)| ≤ 4 * ε * M)
    {H : ℝ} {a b : ℝ × LeafPath ι}
    (ham : a ∈ leafDistAux tr cs) (hap : 0 < a.1) (hag : isGoodLeaf RD hL B M ε a.2)
    (hsm : F_val RD hL h a.2.x ≤ H + 6*ε*RD.L)
    (hbm : b ∈ leafDistAux tr cs) (hbp : 0 < b.1) (hbg : isGoodLeaf RD hL B M ε b.2) :
    (2:ℝ)^(-((M/RD.L)*H + 18*ε*M)) ≤ b.1 := by
  have hpath := treeAligned_leaves RD hL tr h cs hwf ha
  obtain ⟨hv, hla, hlen, hhist, hcha, hμ, _⟩ := hpath a ham hap
  obtain ⟨_, hlb, _, _, hchb, _, hprob⟩ := hpath b hbm hbp
  have hch := goodLeaf_suffix_charge_bound RD hL B hM he a.2 hv hlen hμ hag
    ⟨a.2.charges.length - cs.length, by omega⟩
  simp only [hhist] at hch
  have hsub : ∀ z : List ℝ, z.drop (z.length - cs.length) = cs →
      (z.take (z.length - cs.length)).sum + cs.sum = z.sum := by
    intro z hz
    simpa only [List.sum_append, hz] using
      congrArg List.sum (List.take_append_drop (z.length-cs.length) z)
  have hval := mul_le_mul_of_nonneg_left hsm (div_pos hM RD.hL_pos).le
  have hcancel : M/RD.L*(6*ε*RD.L) = 6*ε*M := by
    field_simp [RD.hL_pos.ne']
  rw [hprob]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith only [hsub _ hcha, hsub _ hchb, (abs_le.mp hch).2, hval, hcancel,
    (abs_le.mp (hF a ham hap hag)).1, (abs_le.mp (hF b hbm hbp hbg)).2]

/- A set linked by edges of cost at most H remains in one child until it
reaches a node with a small remaining reference cost. -/
set_option maxHeartbeats 1500000 in
include hM he in
theorem linked_bound {H : ℝ} (hH : 0 < H) (T : Finset ι) (hT : Linked T RD.dCost H) :
    ∀ (tr : RealTree ι) (h : List (RefObs ι)) (cs : List ℝ),
      tr.WF → treeAligned RD hL h cs tr → noBadGoodPairs RD hL B M ε h cs tr →
      (∀ q ∈ leafDistAux tr cs, 0 < q.1 → isGoodLeaf RD hL B M ε q.2 →
        |q.2.charges.sum - (M/RD.L)*Real.logb 2 (Fintype.card ι : ℝ)| ≤ 4*ε*M) →
      (∀ x ∈ T, ∃ q ∈ leafDistAux tr cs, 0 < q.1 ∧ isGoodLeaf RD hL B M ε q.2 ∧ q.2.x = x) →
      (T.card : ℝ) ≤ (2:ℝ)^((M/RD.L)*H + 18*ε*M) := by
  classical
  have hLpos := RD.hL_pos
  have hone : (1:ℝ) ≤ (2:ℝ)^((M/RD.L)*H + 18*ε*M) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  rcases T.eq_empty_or_nonempty with hem | ⟨x₀,hx₀⟩
  · intro _ _ _ _ _ _ _ _
    rw [hem,Finset.card_empty,Nat.cast_zero]; exact le_trans (by norm_num) hone
  intro tr
  generalize hn : sizeOf tr = n
  induction n using Nat.strong_induction_on generalizing tr with
  | _ n ih =>
  intro h cs hwf ha hnb hF ht
  by_cases small : ∃ x ∈ T, F_val RD hL h x ≤ H + 6*ε*RD.L
  · obtain ⟨x,hx,hv⟩ := small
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
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simpa using hone)
  | single o child =>
    have hsm : sizeOf child < n := by rw [← hn]; simp
    exact ih _ hsm child rfl (o :: h) (0 :: cs) hwf ha hnb hF ht
  | branch band children =>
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
    have together : ∀ x ∈ T, atChild k x := by
      have hclosed : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → RD.dCost x y ≤ H →
          (atChild k x ↔ atChild k y) := by
        intro x hx y hy hne hxy
        constructor
        · intro hkx
          obtain ⟨j,hj⟩ := cover y hy
          rwa [consistent x hx y hy hne hxy k j hkx hj]
        · intro hky
          obtain ⟨j,hj⟩ := cover x hx
          rwa [← consistent x hx y hy hne hxy j k hj hky]
      exact fun y hy ↦ hT _ hclosed x₀ hx₀ y hy hk
    have hkm : children[k] ∈ children := List.getElem_mem _
    have hwk := hc _ hkm
    have hkp : 0 < children[k].1 := by
      obtain ⟨a, _, hp, _, _⟩ := hk
      exact lt_of_le_of_ne hwk.1 (fun hz ↦ by rw [← hz, zero_mul] at hp; exact (lt_irrefl _ hp))
    have hsm : sizeOf children[k].2.2.2 < n := by
      rw [← hn]; exact sizeOf_sub_lt_branch band hkm
    refine ih _ hsm children[k].2.2.2 rfl (children[k].2.2.1 :: h)
      (Real.logb 2 (1 / children[k].1) :: cs)
      hwk.2 (ha _ hkm hkp) (hnb.1 _ hkm hkp) ?_ ?_
    · intro q hq hp hg
      exact hF (children[k].1*q.1,q.2)
        (by
          rw [leafDistAux_branch]
          exact List.mem_flatMap.mpr ⟨children[k],hkm,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
        (mul_pos hkp hp) hg
    · intro x hx
      obtain ⟨q,hq,hp,hg,heq⟩ := together x hx
      exact ⟨q,hq,(mul_pos_iff_of_pos_left hkp).mp hp,hg,heq⟩

end Mesh838
