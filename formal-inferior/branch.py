"""Generate a specialization of the support induction in the pinned source.

The line ranges below refer only to RandomTreeCore.lean at the revision
checked by prepare.py. The new invariant retains the colour of every split.
"""


def branching(source: str) -> str:
    lines = source.splitlines()

    def part(a, b):
        return "\n".join(lines[a-1:b])

    return "\n".join([
        part(1, 3),
        "Modified here to track the common band across distinct children.",
        "-/",
        "import JSP694.RandomTreeCore",
        part(22, 23),
        r"""open JSP694 JSP694.RandomTreeCore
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

set_option maxHeartbeats 2800000 in""",
        part(2399, 2404).replace("buildTreeDist_sep", "buildTreeDist_chromatic"),
        "      Chromatic RD cs p.2 := by",
        part(2418, 2426),
        "    exact Chromatic.leaf _ _ _",
        part(2450, 2454),
        "        Chromatic RD cs p.2 := by",
        part(2468, 2490),
        part(2491, 2492).replace("obtain ⟨h1, h2, h3⟩ := ih", "exact Chromatic.single _ (ih") + ")",
        part(2514, 2536),
        r"""              Chromatic RD (Real.logb 2 (1 / ch.1) :: cs) ch.2.2.2 ∧
              ∀ q ∈ leafDistAux ch.2.2.2 (Real.logb 2 (1 / ch.1) :: cs), 0 < q.1 →
                0 < s.μ q.2.x ∧ d.cell q.2.x = ch.2.1) ∧""",
        part(2551, 2598),
        part(2599, 2601).replace("obtain ⟨hsub1, hsub2, hsub3⟩ := ih", "have hchrom := ih"),
        part(2599, 2601).replace("hsub1, hsub2, hsub3⟩ := ih",
                "hsub1, _, _⟩ := buildTreeDist_sep RD hL B rem"),
        part(2602, 2605).replace("?_, hsub2, hsub3", "hchrom, ?_"),
        part(2606, 2607).replace("hvq, hlenq, hclen, hdrop_h, hdrop_cs, hμq, hμ', hw', hwt", "_, _, _, _, _, _, hμ', hw', _"),
        part(2609, 2613),
        "                exact ⟨hμ, hcons.1⟩",
        part(2634, 2660),
        r"""        refine Chromatic.branch r (fun ch hc ↦ (hch_all ch hc).2.2.1) ?_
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
          exact (d.hcellLt_rev b.2.x a.2.x hμj hμi (by rwa [hci,hcj])).2""",
        part(2753, 2756),
        "end Mesh838.Corridor",
        ""
    ])
