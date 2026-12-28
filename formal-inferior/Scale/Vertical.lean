module
public import Scale.Barrier

/-! Two close copies over each abscissa. -/
@[expose] public section
noncomputable section
namespace LowerHalf.Weighted
open Finset
open scoped Classical

open Filter Topology

abbrev Label := Point × Bool

def lift (d : ℝ) (x : Point) (i : Bool) : Point :=
  (x.1, x.2 + if i then d else 0)

def copies (d : ℝ) (q : Label) : Point := lift d q.1 q.2

@[simp] theorem lift_x (d : ℝ) (x : Point) (i : Bool) : (lift d x i).1 = x.1 := rfl
@[simp] theorem copies_x (d : ℝ) (q : Label) : (copies d q).1 = q.1.1 := rfl

def area (x y z : Point) : ℝ :=
  (y.2-x.2)*(z.1-y.1) - (z.2-y.2)*(y.1-x.1)

def Stable (P : Finset Point) (d : ℝ) : Prop :=
  ∀ x ∈ (P : Set Point), ∀ y ∈ (P : Set Point), ∀ z ∈ (P : Set Point), ∀ i j k : Bool,
    (area x y z < 0 → area (lift d x i) (lift d y j) (lift d z k) < 0) ∧
    (0 < area x y z → 0 < area (lift d x i) (lift d y j) (lift d z k))

theorem stay (x y z : Point) (i j k : Bool) :
    ∀ᶠ d : ℝ in 𝓝 0,
    (area x y z < 0 → area (lift d x i) (lift d y j) (lift d z k) < 0) ∧
    (0 < area x y z → 0 < area (lift d x i) (lift d y j) (lift d z k)) := by
  let g (d : ℝ) := area (lift d x i) (lift d y j) (lift d z k)
  have hc : Continuous g := by
    unfold g area lift
    cases i <;> cases j <;> cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hh : Tendsto g (𝓝 0) (𝓝 (area x y z)) := by
    have h0 : g 0 = area x y z := by simp [g, lift]
    rw [← h0]
    exact hc.tendsto 0

  rcases lt_trichotomy (area x y z) 0 with h | h | h
  · filter_upwards [hh.eventually_lt_const h] with d hd
    exact ⟨fun _ ↦ hd, fun h' ↦ (h.asymm h').elim⟩
  · exact Eventually.of_forall fun _ ↦ ⟨fun h' ↦ (h'.ne h).elim,fun h' ↦ (h'.ne h.symm).elim⟩
  · filter_upwards [hh.eventually_const_lt h] with d hd
    exact ⟨fun h' ↦ (h.asymm h').elim,fun _ ↦ hd⟩

theorem exists_stable (P : Finset Point) : ∃ d : ℝ, 0 < d ∧ Stable P d := by
  have he : ∀ᶠ d : ℝ in 𝓝 0, Stable P d := by
    unfold Stable
    rw [eventually_all_finite P.finite_toSet]
    intro x _
    rw [eventually_all_finite P.finite_toSet]
    intro y _
    rw [eventually_all_finite P.finite_toSet]
    intro z _
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    rw [eventually_all]
    exact stay x y z i j
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, Stable P d := he.filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (hu.and h).exists

def pairs (P : Finset Point) : Finset Label := P ×ˢ univ

@[simp] theorem mem_pairs {P : Finset Point} {q : Label} : q ∈ pairs P ↔ q.1 ∈ P := by
  simp [pairs]

lemma inject_lift {d : ℝ} (hd : 0 < d) {x : Point} {i j : Bool}
    (h : lift d x i = lift d x j) : i = j := by
  have he := congrArg Prod.snd h
  cases i <;> cases j <;> simp [lift,hd.ne'] at *

theorem copies_inj {P : Finset Point} (hf : Set.InjOn Prod.fst (P : Set Point))
    {d : ℝ} (hd : 0 < d) : Set.InjOn (copies d) (pairs P : Set Label) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
  have hxy := congrArg Prod.fst eq
  have he : x = y := hf (mem_pairs.mp hx) (mem_pairs.mp hy) hxy
  subst y
  exact Prod.ext rfl (inject_lift hd eq)

def duplicate (d : ℝ) (P : Finset Point) : Finset Point := (pairs P).image (copies d)

theorem duplicate_card {P : Finset Point} (hf : Set.InjOn Prod.fst (P : Set Point))
    {d : ℝ} (hd : 0 < d) : (duplicate d P).card = 2 * P.card := by
  rw [duplicate,card_image_of_injOn (copies_inj hf hd)]
  simp [pairs, Nat.mul_comm]

lemma axis {x y z : Point} (h : x ≠ y) (e : x.1 = y.1) (ha : area x y z = 0) :
    z.1 = y.1 := by
  have hn : y.2 ≠ x.2 := fun f ↦ h (Prod.ext e f.symm)
  simp only [area, e, sub_self, mul_zero, sub_zero, mul_eq_zero,
    sub_ne_zero.mpr hn, false_or, sub_eq_zero] at ha
  exact ha

lemma rotate (x y z : Point) : area y z x = area x y z := by
  unfold area
  ring

theorem duplicate_nt {P : Finset Point} (hn : NoThree (P : Set Point))
    (hf : Set.InjOn Prod.fst (P : Set Point)) {d : ℝ} (hs : Stable P d) :
    NoThree (duplicate d P : Set Point) := by
  intro p hp q hq r hr hpq hqr hpr he
  have he0 : area p q r = 0 := sub_eq_zero.mpr he
  obtain ⟨⟨x,i⟩, hx, rfl⟩ := mem_image.mp hp
  obtain ⟨⟨y,j⟩, hy, rfl⟩ := mem_image.mp hq
  obtain ⟨⟨z,k⟩, hz, rfl⟩ := mem_image.mp hr
  have hx' : x ∈ P := mem_pairs.mp hx
  have hy' : y ∈ P := mem_pairs.mp hy
  have hz' : z ∈ P := mem_pairs.mp hz
  change area (lift d x i) (lift d y j) (lift d z k) = 0 at he0
  have fail (e : x = y) (f : z = y) : False := by
    subst x z
    cases i <;> cases j <;> cases k <;> first | exact hpq rfl | exact hqr rfl | exact hpr rfl
  by_cases e : x = y
  · have t := axis hpq (by rw [copies_x, copies_x]; exact congrArg Prod.fst e) he0
    exact fail e (hf hz' hy' t)
  by_cases f : y = z
  · have t := axis hqr (by rw [copies_x, copies_x]; exact congrArg Prod.fst f)
      ((rotate _ _ _).trans he0)
    exact e ((hf hx' hz' t).trans f.symm)
  by_cases g : x = z
  · have t := axis hpr.symm (by rw [copies_x, copies_x]; exact congrArg Prod.fst g.symm)
      ((rotate _ _ _).trans ((rotate _ _ _).trans he0))
    exact e (hf hy' hx' t).symm
  have hne : area x y z ≠ 0 := sub_ne_zero.mpr (hn x hx' y hy' z hz' e f g)
  rcases hne.lt_or_gt with h | h
  · exact (hs x hx' y hy' z hz' i j k).1 h |>.ne he0
  · exact (hs x hx' y hy' z hz' i j k).2 h |>.ne he0.symm

end LowerHalf.Weighted
