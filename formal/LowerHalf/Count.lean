import LowerHalf.Walk

/-! Counting the walks by their support and the cost of each edge. -/
namespace LowerHalf
open Finset
noncomputable section
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool

lemma bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

/-- Every convex subset, including the empty set and singletons. -/
def polygons (P : Finset Point) : Finset (Finset Point) :=
  P.powerset.filter (fun S => Extreme (S : Set Point))

theorem polygons_mono {P Q : Finset Point} (h : P ⊆ Q) :
    polygons P ⊆ polygons Q := filter_subset_filter _ (powerset_mono.mpr h)

variable {α δ : Type}

namespace Code
variable {c : Code α δ} {b : Bool} {v : α → ℝ}
  {I : Finset δ} {V : ℕ → α} {w : δ → ℕ}

/-- The next vertex is recovered from the current vertex and a short message. -/
structure Messages (c : Code α δ) (w : δ → ℕ) where
  send : (d : δ) → α → Bits (w d)
  decode : ∀ ⦃b x y z d⦄, c.Cross b x y d → c.Cross b x z d → send d y = send d z → y = z

def Budget (c : Code α δ) (b : Bool) (w : δ → ℕ) (B : ℕ) : Prop :=
  ∀ ⦃I V⦄, c.Walk b I V → ∑ d ∈ I, w d ≤ B

theorem Messages.unique (m : c.Messages w) {U : ℕ → α}
    (h : c.Walk b I V) (hu : c.Walk b I U) (h0 : V 0 = U 0)
    (hs : ∀ d ∈ I, m.send d (V (c.rank d + 1)) = m.send d (U (c.rank d + 1))) :
    V = U := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_cases hn : ∀ d ∈ I, c.rank d ≠ n
    · exact (h.rest n hn).symm.trans (ih.trans (hu.rest n hn))
    push Not at hn
    obtain ⟨d,hd,rfl⟩ := hn
    have hc := h.hit hd
    rw [ih] at hc
    exact m.decode hc (hu.hit hd) (hs _ hd)

variable [Fintype α]
def fromSupport (c : Code α δ) (b : Bool) (I : Finset δ) : Finset (Finset α) :=
  univ.filter (fun s => ∃ V, c.Walk b I V ∧ Set.range V = (s : Set α))

theorem Messages.count_fixed (m : c.Messages w) {B : ℕ} (hB : c.Budget b w B)
    (I : Finset δ) : #(c.fromSupport b I) ≤ Fintype.card α * 2^B := by
  by_cases hn : (c.fromSupport b I).Nonempty
  · have aux : ∀ s : ↥(c.fromSupport b I), ∃ V, c.Walk b I V ∧ Set.range V = (s.val : Set α) :=
      fun s => (mem_filter.mp s.property).2
    choose V hv hr using aux
    let enc : ↥(c.fromSupport b I) → α × ((d : I) → Bits (w d)) :=
      fun s => (V s 0, fun d => m.send d (V s (c.rank d + 1)))
    have hi : Function.Injective enc := by
      intro s t he
      have hh := m.unique (hv s) (hv t) (congrArg Prod.fst he)
        (fun d hd => congrFun (congrArg Prod.snd he) ⟨d,hd⟩)
      apply Subtype.ext
      apply Finset.coe_injective
      rw [← hr s, ← hr t, hh]
    obtain ⟨x,hx⟩ := hn
    have hl := Fintype.card_le_of_injective enc hi
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi] at hl
    simp only [bits_card, prod_pow_eq_pow_sum] at hl
    have hsum : ∑ d : I, w d = ∑ d ∈ I, w d := (sum_subtype I (fun _ => Iff.rfl) w).symm
    rw [hsum] at hl
    exact hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hB (hv ⟨x,hx⟩))))
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

variable [Fintype δ]

def chains (p : α → Point) (b : Bool) : Finset (Finset α) :=
  univ.filter (IsChain p b)

theorem Messages.count_chains (m : c.Messages w) {B L : ℕ} (hB : c.Budget b w B)
    (hL : Fintype.card α = 2^L) {p : α → Point} (hp : c.Realizes p) :
    #(chains p b) ≤ 2^(1+Fintype.card δ+L+B) := by
  let U := univ.biUnion (c.fromSupport b)
  have hsub : chains p b ⊆ insert ∅ U := by
    intro s hs
    by_cases he : s.Nonempty
    · obtain ⟨I,V,hV,hR⟩ := trace (hp.ordered b) he (hp.rising (mem_filter.mp hs).2)
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨I,mem_univ _,mem_filter.mpr ⟨mem_univ _,V,hV,hR⟩⟩)
    · exact mem_insert.mpr (.inl (not_nonempty_iff_eq_empty.mp he))
  have hcard : #U ≤ 2^Fintype.card δ * (2^L * 2^B) := by
    apply card_biUnion_le.trans
    have hsum := sum_le_card_nsmul (univ : Finset (Finset δ))
      (fun I => #(c.fromSupport b I)) _ (fun I _ => m.count_fixed hB I)
    simpa only [smul_eq_mul, card_univ, Fintype.card_finset, hL] using hsum
  apply (card_le_card hsub).trans
  apply (card_insert_le _ _).trans
  rw [← pow_add, ← pow_add] at hcard
  rw [show 1 + Fintype.card δ + L + B = 1 + (Fintype.card δ + (L + B)) by omega,
    pow_add, pow_one]
  have hpos : 0 < 2 ^ (Fintype.card δ + (L+B)) := by positivity
  omega



theorem Messages.planar (m : c.Messages w) {B : Bool → ℕ} {L : ℕ}
    (hB : ∀ b, c.Budget b w (B b)) (hL : Fintype.card α = 2^L) :
    ∃ P : Finset Point, #P = 2^L ∧ General (P : Set Point) ∧
      #(polygons P) ≤ 2^(2*(1+Fintype.card δ+L)+B true+B false) := by
  obtain ⟨p,hp⟩ := c.realize
  let P := univ.image p
  have hi : Function.Injective p := fun _ _ he => hp.injective (congrArg Prod.fst he)
  have he : (P : Set Point) = Set.range p := by simp [P]
  refine ⟨P, (card_image_of_injective _ hi).trans (card_univ.trans hL),
    he.symm ▸ hp.general, ?_⟩
  let join : Finset α × Finset α → Finset Point := fun t => (t.1 ∪ t.2).image p
  have hsub : polygons P ⊆ ((chains p true) ×ˢ (chains p false)).image join := by
    intro T ht
    obtain ⟨ht',hext⟩ := mem_filter.mp ht
    have hu := mem_powerset.mp ht'
    let s := univ.filter (fun x => p x ∈ T)
    have hst : s.image p = T := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hx).2
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu hz)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
    rw [← hst, coe_image] at hext
    obtain ⟨a,b,ha,hb,hab⟩ := cover hp.general hext
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩,?_⟩
    exact (congrArg (image p) hab.symm).trans hst
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul (m.count_chains (hB true) hL hp)
    (m.count_chains (hB false) hL hp)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Code
end
end LowerHalf
