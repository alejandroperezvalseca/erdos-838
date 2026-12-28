/-
Copyright 2026 Qin Zhao (Drag0ndddd1118)
Licensed under the Apache License, Version 2.0 (see LICENSE).
Modified here to track the common band across distinct children.
-/
import JSP694.RandomTreeCore
open scoped BigOperators
open Erdos838 JSP694.FDist JSP694.FiniteInfo JSP694.PosetLaw JSP694.DenseBand JSP694.RefProcess JSP694.RefDynamics JSP694.RefTraj
open JSP694 JSP694.RandomTreeCore
namespace Mesh838.Corridor

inductive Chromatic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) : List ℝ → RealTree ι → Prop where
  | leaf (cs x h) : Chromatic RD cs (.leaf x h)
  | single {cs child} (o) (h : Chromatic RD (0 :: cs) child) :
      Chromatic RD cs (.single o child)
  | branch {cs : List ℝ} {band : ℕ} {l : List (ℝ × (ℕ × ℕ) × RefObs ι × RealTree ι)}
      (r : Fin RD.q)
      (h : ∀ ch ∈ l, Chromatic RD (Real.logb 2 (1 / ch.1) :: cs) ch.2.2.2)
      (cross : ∀ i j : Fin l.length, i ≠ j →
        ∀ a ∈ leafDistAux l[i].2.2.2 (Real.logb 2 (1 / l[i].1) :: cs),
        ∀ b ∈ leafDistAux l[j].2.2.2 (Real.logb 2 (1 / l[j].1) :: cs),
          0 < l[i].1 * a.1 → 0 < l[j].1 * b.1 → RD.band a.2.x b.2.x = r) :
      Chromatic RD cs (.branch band l)

set_option maxHeartbeats 2800000 in
theorem buildTreeDist_chromatic {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (RD : RestrictionData ι) (hL : LargeL RD.H RD.hH RD.L) (B : Fin RD.q → Bool) :
    ∀ (rem : ℕ) (h : List (RefObs ι)) (w : List (Option (ℕ × ℕ))) (cs : List ℝ)
      (p : ℝ × RealTree ι),
      p ∈ (buildTreeDist RD hL B h w rem).support → 0 < p.1 →
      validHist RD hL h → 0 < wMass RD hL B h w → cs.length = h.length →
      Chromatic RD cs p.2 := by
  have hpos_mul : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a * b → 0 < a ∧ 0 < b := fun ha hb hab ↦
    ⟨lt_of_le_of_ne ha (fun e ↦ by rw [← e, zero_mul] at hab; exact lt_irrefl 0 hab),
     lt_of_le_of_ne hb (fun e ↦ by rw [← e, mul_zero] at hab; exact lt_irrefl 0 hab)⟩
  intro rem
  induction rem with
  | zero =>
    intro h w cs p hp hpos hv hw hlen
    rw [buildTreeDist] at hp
    obtain ⟨qx, hqx, rfl⟩ := List.mem_map.mp hp
    exact Chromatic.leaf _ _ _
  | succ rem ih =>
    intro h w cs p hp hpos hv hw hlen
    set s := refPosterior RD hL h
    set spec := stateSpec RD hL s
    have hinact_case : isActiveKind B spec.kind = false →
        Chromatic RD cs p.2 := by
      intro hinact
      rw [buildTreeDist_succ_inactive RD hL B h w rem (Or.inl hinact)] at hp
      simp only [FDist.bind, FDist.map, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨qo, hqo, qm, hqm, rfl⟩ := hp
      obtain ⟨qsub, hqsub, rfl⟩ := hqm
      dsimp only at hpos
      have ⟨hqop, hqsubp⟩ := hpos_mul ((enlargedObsDist RD hL B h w).nonneg qo hqo)
        ((buildTreeDist RD hL B (qo.2 :: h) (none :: w) rem).nonneg qsub hqsub) hpos
      unfold enlargedObsDist at hqo
      obtain ⟨o', _, eo⟩ := List.mem_map.mp hqo
      have hqo_eq : o' = qo.2 := congrArg Prod.snd eo
      have hq_pos : 0 < ∑ x : ι, (enlargedPosterior RD hL B h w).μ x * spec.lik x qo.2 := by
        have := congrArg Prod.fst eo; rw [hqo_eq] at this; dsimp only at this; dsimp only [spec, s]; rw [this]; exact hqop
      have hrel := wMass_cons_inactive RD hL B h w hinact qo.2
      dsimp only at hrel
      have hnum_pos : 0 < ∑ x : ι, (if wOf RD hL B h x = w then s.μ x else 0) * spec.lik x qo.2 := by
        dsimp only [enlargedPosterior] at hq_pos; rw [dite_eq_left hw] at hq_pos; dsimp only at hq_pos
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at hq_pos
        exact (div_pos_iff_of_pos_right hw).mp hq_pos
      rw [← hrel] at hnum_pos
      have ⟨hPo_pos, hwo_pos⟩ := hpos_mul
        (Finset.sum_nonneg fun x' _ ↦ mul_nonneg (s.hnn x') (spec.hlik_nn x' _))
        (wMass_nonneg ..) hnum_pos
      exact Chromatic.single _ (ih (qo.2 :: h) (none :: w) (0 :: cs) qsub hqsub hqsubp
        ⟨hPo_pos, hv⟩ hwo_pos (by simp [hlen]))
    cases hk : spec.kind with
    | dense r =>
      by_cases hBr : B r = true
      · rw [buildTreeDist_succ_active RD hL B h w rem hk hBr hw] at hp
        simp only [FDist.bind, FDist.map, List.mem_flatMap, List.mem_map] at hp
        obtain ⟨qΓ, hqΓ, qm, hqm, rfl⟩ := hp
        obtain ⟨qch, hqch, rfl⟩ := hqm
        dsimp only at hpos
        have ⟨hqΓp, hqchp⟩ := hpos_mul ((chainDist RD hL B h w hk hw).nonneg qΓ hqΓ)
          ((buildChildrenDist ..).nonneg qch hqch) hpos
        set d := getDenseData spec hk
        set Γ := qΓ.2
        have hΓmem : Γ ∈ d.cells.powerset.filter (IsChainSet DenseBandInput.cellLt) := by
          unfold chainDist at hqΓ; obtain ⟨Γ', hΓ', e⟩ := List.mem_map.mp hqΓ
          have he2 : Γ' = Γ := congrArg Prod.snd e
          rw [← he2]; exact Finset.mem_toList.mp hΓ'
        have hch_inv : ∀ (l : List (ℕ × ℕ)) (ql : ℝ × List (ℝ × (ℕ × ℕ) × RefObs ι × RealTree ι)),
            ql ∈ (buildChildrenDist RD hL B h w (pCell RD hL B h w d.u d.cell Γ)
              (fun c ↦ childObsDist RD hL B h w hk c)
              (fun c o ↦ buildTreeDist RD hL B (o :: h) (some c :: w) rem) l).support →
            0 < ql.1 → l.Nodup → (∀ c ∈ l, c ∈ Γ) →
            (∀ c ∈ l, 0 < pCell RD hL B h w d.u d.cell Γ c) →
            (∀ ch ∈ ql.2, 0 < ch.1 ∧ ch.2.1 ∈ Γ ∧
              Chromatic RD (Real.logb 2 (1 / ch.1) :: cs) ch.2.2.2 ∧
              ∀ q ∈ leafDistAux ch.2.2.2 (Real.logb 2 (1 / ch.1) :: cs), 0 < q.1 →
                0 < s.μ q.2.x ∧ d.cell q.2.x = ch.2.1) ∧
            (ql.2.Pairwise fun ch₁ ch₂ ↦ ch₁.2.1 ≠ ch₂.2.1) := by
          intro l; induction l with
          | nil =>
            intro ql hql _ _ _ _
            simp [buildChildrenDist, FDist.pure] at hql; subst hql; simp
          | cons c rest ihr =>
            intro ql hql hqlp hnd hsub hpos_cells
            obtain ⟨hcnr, hrest_nd⟩ := List.nodup_cons.mp hnd
            simp only [buildChildrenDist, FDist.bind, FDist.map, List.mem_flatMap, List.mem_map] at hql
            obtain ⟨qo, hqo, qm1, hqm1, rfl⟩ := hql
            obtain ⟨qsub, hqsub, qm2, hqm2, rfl⟩ := hqm1
            obtain ⟨qtl, hqtl, rfl⟩ := hqm2
            dsimp only at hqlp
            have ⟨hqop, hrestp⟩ := hpos_mul ((childObsDist RD hL B h w hk c).nonneg qo hqo)
              (mul_nonneg ((buildTreeDist RD hL B (qo.2 :: h) (some c :: w) rem).nonneg qsub hqsub)
                ((buildChildrenDist ..).nonneg qtl hqtl)) hqlp
            have ⟨hqsubp, hqtlp⟩ := hpos_mul
              ((buildTreeDist RD hL B (qo.2 :: h) (some c :: w) rem).nonneg qsub hqsub)
              ((buildChildrenDist ..).nonneg qtl hqtl) hrestp
            obtain ⟨htl_inv, htl_pw⟩ := ihr qtl hqtl hqtlp hrest_nd
              (fun c' hc' ↦ hsub c' (by simp [hc']))
              (fun c' hc' ↦ hpos_cells c' (by simp [hc']))
            have hpc_pos : 0 < pCell RD hL B h w d.u d.cell Γ c := hpos_cells c (by simp)
            have hrc_pos : 0 < rCell RD hL B h w d.cell c := by
              by_contra hnp
              have hr0 := le_antisymm (not_lt.mp hnp) (rCell_nonneg ..)
              have : pCell RD hL B h w d.u d.cell Γ c = 0 := by
                dsimp only [pCell]; split_ifs; rfl; rw [hr0, mul_zero, zero_div]
              linarith
            have hm_pos : 0 < ∑ x : ι, if 0 < s.μ x ∧ d.cell x = c ∧ wOf RD hL B h x = w then s.μ x else 0 := by
              by_contra hnp
              have hm0 := le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun x _ ↦ by split_ifs; exact s.hnn x; exact le_rfl)
              have hrc0 : rCell RD hL B h w d.cell c = 0 := by
                dsimp only [rCell]; split_ifs; rfl; rw [hm0, zero_div]
              linarith
            unfold childObsDist at hqo; rw [dite_eq_left hm_pos] at hqo
            obtain ⟨o', _, eo⟩ := List.mem_map.mp hqo
            have hqo_eq : o' = qo.2 := congrArg Prod.snd eo
            have hnum_pos : 0 < ∑ x : ι, (if 0 < s.μ x ∧ d.cell x = c ∧ wOf RD hL B h x = w then s.μ x else 0) * spec.lik x qo.2 := by
              have := congrArg Prod.fst eo; rw [hqo_eq] at this; dsimp only at this; rw [← this] at hqop
              exact (div_pos_iff_of_pos_right hm_pos).mp hqop
            have hrel := wMass_cons_active RD hL B h w hk hBr c qo.2
            dsimp only at hrel
            have hprod_pos : 0 < (∑ x' : ι, s.μ x' * spec.lik x' qo.2) * wMass RD hL B (qo.2 :: h) (some c :: w) :=
              hrel.symm ▸ hnum_pos
            have ⟨hPo_pos, hwo_pos⟩ := hpos_mul
              (Finset.sum_nonneg fun x' _ ↦ mul_nonneg (s.hnn x') (spec.hlik_nn x' _))
              (wMass_nonneg ..) hprod_pos
            have hchrom := ih (qo.2 :: h) (some c :: w)
              (Real.logb 2 (1 / pCell RD hL B h w d.u d.cell Γ c) :: cs) qsub hqsub hqsubp
              ⟨hPo_pos, hv⟩ hwo_pos (by simp [hlen])
            obtain ⟨hsub1, _, _⟩ := buildTreeDist_sep RD hL B rem (qo.2 :: h) (some c :: w)
              (Real.logb 2 (1 / pCell RD hL B h w d.u d.cell Γ c) :: cs) qsub hqsub hqsubp
              ⟨hPo_pos, hv⟩ hwo_pos (by simp [hlen])
            refine ⟨?_, ?_⟩
            · intro ch hch
              rcases List.mem_cons.mp hch with rfl | hmem_tl
              · refine ⟨hpc_pos, hsub c (by simp), hchrom, ?_⟩
                intro q hq hqp
                obtain ⟨_, _, _, _, _, _, hμ', hw', _⟩ := hsub1 q hq hqp
                have hμ := ((bayesUpdateState_pos_iff s spec qo.2 hPo_pos q.2.x).mp hμ').1
                have hcons : d.cell q.2.x = c ∧ wOf RD hL B h q.2.x = w := by
                  dsimp only [wOf] at hw'
                  rw [stepCellOpt_of_dense (stateSpec RD hL (refPosterior RD hL h)) B hk q.2.x, ite_eq_left hBr] at hw'
                  simpa only [List.cons.injEq, Option.some.injEq] using hw'
                exact ⟨hμ, hcons.1⟩
              · exact htl_inv ch hmem_tl
            · refine List.pairwise_cons.mpr ⟨?_, htl_pw⟩
              intro ch' hch'
              have hmem_rest : ∀ (m : List (ℕ × ℕ)) (qm : ℝ × List (ℝ × (ℕ × ℕ) × RefObs ι × RealTree ι)),
                  qm ∈ (buildChildrenDist RD hL B h w (pCell RD hL B h w d.u d.cell Γ)
                    (fun c ↦ childObsDist RD hL B h w hk c)
                    (fun c o ↦ buildTreeDist RD hL B (o :: h) (some c :: w) rem) m).support →
                  ch' ∈ qm.2 → ch'.2.1 ∈ m := by
                intro m; induction m with
                | nil => intro qm hqm hm; simp [buildChildrenDist, FDist.pure] at hqm; subst hqm; simp at hm
                | cons a rest' ihm =>
                  intro qm hqm hm
                  simp only [buildChildrenDist, FDist.bind, FDist.map, List.mem_flatMap, List.mem_map] at hqm
                  obtain ⟨_, _, qm1', hqm1', rfl⟩ := hqm
                  obtain ⟨_, _, qm2', hqm2', rfl⟩ := hqm1'
                  obtain ⟨qtl', hqtl', rfl⟩ := hqm2'
                  rcases List.mem_cons.mp hm with rfl | h'
                  · simp
                  · exact List.mem_cons_of_mem _ (ihm qtl' hqtl' h')
              intro e
              have hmem_c : ch'.2.1 ∈ rest := hmem_rest rest qtl hqtl hch'
              dsimp only at e
              exact hcnr (e ▸ hmem_c)
        obtain ⟨hch_all, hch_pw⟩ := hch_inv _ qch hqch hqchp (Finset.nodup_toList _)
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).1)
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2)
        have hΓch : IsChainSet DenseBandInput.cellLt Γ := (Finset.mem_filter.mp hΓmem).2
        refine Chromatic.branch r (fun ch hc ↦ (hch_all ch hc).2.2.1) ?_
        intro i j hne a ha b hb ha' hb'
        obtain ⟨hi,hiΓ,_,hia⟩ := hch_all qch.2[i] (List.getElem_mem _)
        obtain ⟨hj,hjΓ,_,hjb⟩ := hch_all qch.2[j] (List.getElem_mem _)
        obtain ⟨hμi,hci⟩ := hia a ha ((mul_pos_iff_of_pos_left hi).mp ha')
        obtain ⟨hμj,hcj⟩ := hjb b hb ((mul_pos_iff_of_pos_left hj).mp hb')
        have hcell : qch.2[i].2.1 ≠ qch.2[j].2.1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hch_pw.rel_getElem_of_lt i.isLt j.isLt hlt
          · exact (hch_pw.rel_getElem_of_lt j.isLt i.isLt hgt).symm
        rcases hΓch _ hiΓ _ hjΓ hcell with hlt | hlt
        · exact (d.hcellLt_rev a.2.x b.2.x hμi hμj (by rwa [hci,hcj])).2
        · rw [RD.hband_symm]
          exact (d.hcellLt_rev b.2.x a.2.x hμj hμi (by rwa [hci,hcj])).2
      · exact hinact_case (by dsimp only [spec, s] at hk; rw [hk]; simp [isActiveKind, hBr])
    | heavy _ => exact hinact_case (by dsimp only [spec, s] at hk; rw [hk]; simp [isActiveKind])
    | sparse => exact hinact_case (by dsimp only [spec, s] at hk; rw [hk]; simp [isActiveKind])
    | done => exact hinact_case (by dsimp only [spec, s] at hk; rw [hk]; simp [isActiveKind])
end Mesh838.Corridor
