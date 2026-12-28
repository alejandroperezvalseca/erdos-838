module
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

-- LowerHalf/Basic.lean

/-! Binary cuts and planar convexity for Erdős problem 838. -/

namespace LowerHalf

abbrev Point := ℝ × ℝ

/-- All members are vertices. The empty set is included. -/
def Extreme (S : Set Point) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p})

/-- The slope of the chord. Only used between points with distinct abscissae. -/
noncomputable def slope (p q : Point) : ℝ := (q.2-p.2)/(q.1-p.1)

def General (S : Set Point) : Prop :=
  Set.InjOn Prod.fst S ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    p.1 < q.1 → q.1 < r.1 → slope p q ≠ slope q r

end LowerHalf

-- LowerHalf/Geometry.lean

/-! A polygon is covered by a cup and a cap. -/
namespace LowerHalf
open Finset
noncomputable section

/-- Height on the chord from x to z above the abscissa of y. -/
def height (x y z : Point) : ℝ :=
  (z.1-y.1)/(z.1-x.1) * x.2 + (y.1-x.1)/(z.1-x.1) * z.2

lemma chord_mem {x y z : Point} {S : Set Point}
    (hx : x ∈ S) (hz : z ∈ S) (hl : x.1 < y.1) (hr : y.1 < z.1) :
    (y.1, height x y z) ∈ convexHull ℝ S := by
  have hp : 0 < z.1-x.1 := by linarith
  have h := convex_convexHull ℝ S (subset_convexHull ℝ S hx) (subset_convexHull ℝ S hz)
    (div_nonneg (sub_nonneg.mpr hr.le) hp.le)
    (div_nonneg (sub_nonneg.mpr hl.le) hp.le) (by field_simp; ring)
  convert h using 1
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · rfl

lemma vertical_mem {a b : ℝ} {y : Point} {S : Set Point}
    (ha : (y.1,a) ∈ convexHull ℝ S) (hb : (y.1,b) ∈ convexHull ℝ S)
    (hl : a < y.2) (hr : y.2 < b) : y ∈ convexHull ℝ S := by
  have hp : 0 < b-a := by linarith
  have h := convex_convexHull ℝ S ha hb
    (div_nonneg (sub_nonneg.mpr hr.le) hp.le)
    (div_nonneg (sub_nonneg.mpr hl.le) hp.le) (by field_simp; ring)
  convert h using 1
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> ring

lemma height_signs {x y z : Point} (hl : x.1 < y.1) (hr : y.1 < z.1) :
    (slope x y < slope y z → y.2 < height x y z) ∧
    (slope y z < slope x y → height x y z < y.2) := by
  have hp : 0 < z.1-x.1 := by linarith
  have hu : 0 < y.1-x.1 := by linarith
  have hv : 0 < z.1-y.1 := by linarith
  unfold slope height
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

variable {α : Type}

def Turns (p : α → Point) (b : Bool) (x y z : α) : Prop :=
  if b then slope (p x) (p y) < slope (p y) (p z)
  else slope (p y) (p z) < slope (p x) (p y)

def IsChain (p : α → Point) (b : Bool) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    (p x).1 < (p y).1 → (p y).1 < (p z).1 → Turns p b x y z

def GoodAt (p : α → Point) (s : Finset α) (b : Bool) (y : α) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, (p x).1 < (p y).1 → (p y).1 < (p z).1 → Turns p b x y z

lemma dichotomy {p : α → Point} {s : Finset α} (g : General (Set.range p))
    (h : Extreme (p '' (s : Set α))) {y : α} (hy : y ∈ s) :
    GoodAt p s true y ∨ GoodAt p s false y := by
  by_contra! hbad
  obtain ⟨hl, hr⟩ := hbad
  unfold GoodAt at hl hr
  push Not at hl hr
  obtain ⟨a, ha, b, hb, hal, hbr, hl⟩ := hl
  obtain ⟨c, hc, d, hd, hcl, hdr, hr⟩ := hr
  have n₁ := g.2 _ ⟨a, rfl⟩ _ ⟨y,rfl⟩ _ ⟨b,rfl⟩ hal hbr
  have n₂ := g.2 _ ⟨c, rfl⟩ _ ⟨y,rfl⟩ _ ⟨d,rfl⟩ hcl hdr
  have hx := (height_signs hal hbr).2
    (lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm n₁))
  have hz := (height_signs hcl hdr).1 (lt_of_le_of_ne (le_of_not_gt hr) n₂)
  apply h _ ⟨y,hy,rfl⟩
  apply vertical_mem _ _ hx hz
  · exact chord_mem ⟨⟨a,ha,rfl⟩, fun e => hal.ne (congrArg Prod.fst e)⟩
      ⟨⟨b,hb,rfl⟩, fun e => hbr.ne (congrArg Prod.fst e.symm)⟩ hal hbr
  · exact chord_mem ⟨⟨c,hc,rfl⟩, fun e => hcl.ne (congrArg Prod.fst e)⟩
      ⟨⟨d,hd,rfl⟩, fun e => hdr.ne (congrArg Prod.fst e.symm)⟩ hcl hdr

lemma cover [DecidableEq α] {p : α → Point} {s : Finset α} (g : General (Set.range p))
    (h : Extreme (p '' (s : Set α))) :
    ∃ a b : Finset α, IsChain p true a ∧ IsChain p false b ∧ s = a ∪ b := by
  classical
  have aux (o : Bool) : IsChain p o (s.filter (GoodAt p s o)) := by
    intro x hx y hy z hz
    exact (mem_filter.mp hy).2 x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
  refine ⟨_, _, aux true, aux false, ?_⟩
  ext x
  simp only [mem_union, mem_filter]
  exact ⟨fun hx => (dichotomy g h hx).imp (And.intro hx) (And.intro hx),
    fun he => he.elim And.left And.left⟩

end
end LowerHalf

-- LowerHalf/Tree.lean

/-! A planar realization of a finite binary code with independently ordered slopes. -/
namespace LowerHalf
open Finset
noncomputable section

structure Code (α δ : Type) where
  bit : α → δ → Bool
  time : δ → ℕ
  rank : δ → ℕ
  separates : Function.Injective bit
  clock : Function.Injective time
  priority : Function.Injective rank

variable {α δ : Type}

namespace Code
variable (c : Code α δ)

/-- The first differing bit, traversed in the direction determined by b. -/
def Cross (b : Bool) (x y : α) (d : δ) : Prop :=
  c.bit x d = !b ∧ c.bit y d = b ∧ ∀ e, c.time e < c.time d → c.bit x e = c.bit y e

lemma Cross.diff {c : Code α δ} {b : Bool} {x y : α} {d : δ} (h : c.Cross b x y d) :
    c.bit x d ≠ c.bit y d := by rw [h.1,h.2.1]; cases b <;> decide

lemma Cross.rev {c : Code α δ} {b : Bool} {x y : α} {d : δ} (h : c.Cross b x y d) :
    c.Cross (!b) y x d :=
  ⟨by rw [Bool.not_not, h.2.1], h.1, fun e he => (h.2.2 _ he).symm⟩

lemma Cross.uniq {c : Code α δ} {b : Bool} {x y : α} {d e : δ}
    (h : c.Cross b x y d) (k : c.Cross b x y e) : d = e := by
  apply c.clock
  exact le_antisymm (le_of_not_gt fun h' => k.diff (h.2.2 _ h'))
    (le_of_not_gt fun h' => h.diff (k.2.2 _ h'))

lemma Cross.next_ne {c : Code α δ} {b : Bool} {x y z : α} {d e : δ}
    (h : c.Cross b x y d) (k : c.Cross b y z e) : d ≠ e := by
  rintro rfl
  have hh := h.2.1.symm.trans k.1
  cases b <;> contradiction

theorem distinct [Fintype δ] {x y : α} (hne : x ≠ y) :
    ∃ d, c.Cross true x y d ∨ c.Cross true y x d := by
  classical
  have h : ∃ d, c.bit x d ≠ c.bit y d := by
    by_contra! hh
    exact hne (c.separates (funext hh))
  let s := univ.filter (fun d => c.bit x d ≠ c.bit y d)
  have he : s.Nonempty := by
    obtain ⟨d,hd⟩ := h
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  obtain ⟨d,hd,hm⟩ := s.exists_min_image c.time he
  have ne := (mem_filter.mp hd).2
  have hp : ∀ e, c.time e < c.time d → c.bit x e = c.bit y e := by
    intro e ht
    by_contra hh
    exact ht.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine ⟨d,?_⟩
  cases hx : c.bit x d <;> cases hy : c.bit y d
  · exact (ne (hx.trans hy.symm)).elim
  · exact .inl ⟨hx,hy,hp⟩
  · exact .inr ⟨hy,hx,fun e ht => (hp _ ht).symm⟩
  · exact (ne (hx.trans hy.symm)).elim

def Near (d : δ) (u v : Point) : Prop :=
  u.1 < v.1 ∧ 2*(c.rank d : ℝ)-1 < slope u v ∧ slope u v < 2*(c.rank d : ℝ)+1

def Realizes (p : α → Point) : Prop :=
  ∀ ⦃x y d⦄, c.Cross true x y d → c.Near d (p x) (p y)

def shift (r K : ℝ) (u : Point) : Point := (u.1+K,u.2+2*r*K)

lemma shift_same (r K : ℝ) (d : δ) (u v : Point) :
    c.Near d (shift r K u) (shift r K v) ↔ c.Near d u v := by
  simp [Near, shift, slope]

lemma large_shift [Fintype α] (p : α → Point) (d : δ) :
    ∃ K : ℝ, ∀ x y, c.Near d (p x) (shift (c.rank d) K (p y)) := by
  let r : ℝ := c.rank d
  let F : α × α → ℝ := fun xy =>
    |(p xy.2).1 - (p xy.1).1| +
    |(p xy.2).2 - (p xy.1).2 - 2*r*((p xy.2).1-(p xy.1).1)|
  obtain ⟨B,hB⟩ := (Set.finite_range F).bddAbove
  refine ⟨B + 1, fun x y => ?_⟩
  let a := (p y).1 - (p x).1
  let b := (p y).2 - (p x).2 - 2*r*a
  have h : |a| + |b| ≤ B := hB ⟨(x,y),rfl⟩
  have h' : |b| < (p y).1 + (B+1) - (p x).1 := by
    have := neg_le_abs a
    unfold a at this h
    linarith
  have hpos := lt_of_le_of_lt (abs_nonneg _) h'
  obtain ⟨hl,hu⟩ := abs_lt.mp h'
  unfold b a r at hl hu
  simp only [Near, shift, slope, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  exact ⟨by linarith, by linarith, by linarith⟩

lemma realize_subset [Fintype α] [DecidableEq δ] (s : Finset δ) :
    ∃ p : α → Point, ∀ x y d, d ∈ s →
      c.bit x d = false → c.bit y d = true →
      (∀ e ∈ s, c.time e < c.time d → c.bit x e = c.bit y e) → c.Near d (p x) (p y) := by
  induction s using Finset.induction_on_min_value c.time with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert d s hds hmin ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨K,hK⟩ := c.large_shift p d
    refine ⟨fun x => if c.bit x d then shift (c.rank d) K (p x) else p x, ?_⟩
    intro x y e he hx hy h
    rcases mem_insert.mp he with he | he
    · subst e
      simpa only [hx,hy, Bool.false_eq_true, ite_false, ite_true] using hK x y
    have hlt : c.time d < c.time e :=
      lt_of_le_of_ne (hmin _ he) (fun hh => hds (c.clock hh ▸ he))
    have hh := h d (mem_insert_self _ _) hlt
    have h₀ := hp x y e he hx hy (fun f hf => h f (mem_insert_of_mem hf))
    simp only [hh]
    split
    · exact (c.shift_same _ _ _ _ _).mpr h₀
    · exact h₀

theorem realize [Fintype α] [Fintype δ] : ∃ p : α → Point, c.Realizes p := by
  classical
  obtain ⟨p,hp⟩ := c.realize_subset univ
  exact ⟨p,fun x y d h => hp x y d (mem_univ _) h.1 h.2.1 (fun e _ => h.2.2 e)⟩



variable {c} {p : α → Point} [Fintype δ]

theorem Realizes.injective (h : c.Realizes p) :
    Function.Injective (fun x => (p x).1) := by
  intro x y he
  by_contra hn
  obtain ⟨d, hd | hd⟩ := c.distinct hn
  · exact (h hd).1.ne he
  · exact (h hd).1.ne he.symm

theorem Realizes.forward (h : c.Realizes p) {x y : α} (hl : (p x).1 < (p y).1) :
    ∃ d, c.Cross true x y d := by
  obtain ⟨d,hd|hd⟩ := c.distinct (show x ≠ y by rintro rfl; exact lt_irrefl _ hl)
  · exact ⟨d,hd⟩
  · exact (hl.not_ge (h hd).1.le).elim

omit [Fintype δ] in
lemma Near.lt {d e : δ} {x y z : Point} (h : c.Near d x y) (k : c.Near e y z)
    (hlt : c.rank d < c.rank e) : slope x y < slope y z := by
  have hv : (c.rank d : ℝ) + 1 ≤ c.rank e := by exact_mod_cast hlt
  linarith [h.2.2, k.2.1]

omit [Fintype δ] in
lemma Near.gt {d e : δ} {x y z : Point} (h : c.Near d x y) (k : c.Near e y z)
    (hlt : c.rank e < c.rank d) : slope y z < slope x y := by
  have hv : (c.rank e : ℝ) + 1 ≤ c.rank d := by exact_mod_cast hlt
  linarith [k.2.2, h.2.1]

theorem Realizes.general (h : c.Realizes p) : General (Set.range p) := by
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    exact congrArg p (h.injective he)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ hl hr
    obtain ⟨d,hd⟩ := h.forward hl
    obtain ⟨e,he⟩ := h.forward hr
    rcases lt_or_gt_of_ne (c.priority.ne (hd.next_ne he)) with hlt | hgt
    · exact ((h hd).lt (h he) hlt).ne
    · exact ((h hd).gt (h he) hgt).ne.symm

/-- Caps are traversed from right to left, so ranks increase for both types. -/
def key (p : α → Point) (b : Bool) (x : α) : ℝ := if b then (p x).1 else -(p x).1

structure Ordered (c : Code α δ) (b : Bool) (v : α → ℝ) : Prop where
  inj : Function.Injective v
  step : ∀ ⦃x y⦄, v x < v y → ∃ d, c.Cross b x y d

def Rising (c : Code α δ) (b : Bool) (v : α → ℝ) (s : Finset α) : Prop :=
  ∀ ⦃x y z d e⦄, x ∈ s → y ∈ s → z ∈ s → v x < v y → v y < v z →
    c.Cross b x y d → c.Cross b y z e → c.rank d < c.rank e

theorem Realizes.ordered (h : c.Realizes p) (b : Bool) : c.Ordered b (key p b) := by
  cases b
  · constructor
    · intro x y hx
      exact h.injective (neg_injective hx)
    · intro x y hl
      obtain ⟨d,hd⟩ := h.forward (show (p y).1 < (p x).1 from neg_lt_neg_iff.mp hl)
      exact ⟨d,hd.rev⟩
  · exact ⟨h.injective, fun _ _ => h.forward⟩

omit [Fintype δ] in
theorem Realizes.rising (h : c.Realizes p) {b : Bool} {s : Finset α}
    (hs : IsChain p b s) : c.Rising b (key p b) s := by
  intro x y z d e hx hy hz hxy hyz hd he
  rcases lt_or_gt_of_ne (c.priority.ne (hd.next_ne he)) with hlt | hgt
  · exact hlt
  cases b
  · have hyx : (p y).1 < (p x).1 := neg_lt_neg_iff.mp hxy
    have hzy : (p z).1 < (p y).1 := neg_lt_neg_iff.mp hyz
    have hf : slope (p y) (p x) < slope (p z) (p y) := hs z hz y hy x hx hzy hyx
    exact (hf.not_ge ((h he.rev).lt (h hd.rev) hgt).le).elim
  · have hf : slope (p x) (p y) < slope (p y) (p z) := hs x hx y hy z hz hxy hyz
    exact (hf.not_ge ((h hd).gt (h he) hgt).le).elim

end Code
end
end LowerHalf

-- LowerHalf/Walk.lean

/-! Encoding a chain by a walk with at most one step at each angular rank. -/
namespace LowerHalf.Code
open Finset
noncomputable section

variable {α δ : Type} {c : Code α δ} {b : Bool} {v : α → ℝ}
  {I : Finset δ} {V : ℕ → α}

structure Walk (c : Code α δ) (b : Bool) (I : Finset δ) (V : ℕ → α) : Prop where
  hit : ∀ ⦃d⦄, d ∈ I → c.Cross b (V (c.rank d)) (V (c.rank d+1)) d
  rest : ∀ n : ℕ, (∀ d ∈ I, c.rank d ≠ n) → V n = V (n+1)

lemma Walk.constant {l r : ℕ} (h : c.Walk b I V) (hl : l ≤ r) (d : δ)
    (ht : ∀ e ∈ I, l ≤ c.rank e → c.rank e < r → c.time d < c.time e) :
    c.bit (V l) d = c.bit (V r) d := by
  induction r, hl using Nat.le_induction with
  | base => rfl
  | succ n hln ih =>
    rw [ih (fun e he hle hen => ht _ he hle (by omega))]
    by_cases hn : ∀ e ∈ I, c.rank e ≠ n
    · rw [h.rest n hn]
    push Not at hn
    obtain ⟨e,he,rfl⟩ := hn
    exact (h.hit he).2.2 _ (ht _ he hln (by omega))

lemma Walk.extend [DecidableEq δ] {x : α} {d : δ}
    (h : c.Walk b I V) (hd : c.Cross b x (V (c.rank d + 1)) d)
    (hs : ∀ e ∈ I, c.rank d < c.rank e) :
    c.Walk b (insert d I) (fun n => if n ≤ c.rank d then x else V n) := by
  constructor
  · intro e he
    rcases mem_insert.mp he with he | he
    · subst e
      simpa only [le_refl, ite_true, Nat.not_succ_le_self, ite_false] using hd
    have h₁ := hs e he
    have h₂ : c.rank d < c.rank e + 1 := by omega
    simpa only [not_le.mpr h₁, not_le.mpr h₂, ite_false] using h.hit he
  · intro n hn
    have hh := hn d (mem_insert_self _ _)
    have h₀ := h.rest n (fun e he => hn e (mem_insert_of_mem he))
    split_ifs <;> first | assumption | rfl | omega

lemma extend_range [DecidableEq α] {s : Finset α} {y x : α} {k : ℕ}
    (h : ∀ n ≤ k+1, V n = y) (hr : Set.range V = (s : Set α)) :
    Set.range (fun n => if n ≤ k then x else V n) = (↑(insert x s) : Set α) := by
  rw [coe_insert, ← hr]
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    dsimp only
    split
    · exact .inl rfl
    · exact .inr ⟨n,rfl⟩
  · rintro (rfl | ⟨n,rfl⟩)
    · exact ⟨0,ite_eq_left (Nat.zero_le _)⟩
    · by_cases ht : n ≤ k
      · exact ⟨k+1, by dsimp only; rw [ite_eq_right (by omega : ¬ k+1 ≤ k), h _ le_rfl, h n (by omega)]⟩
      · exact ⟨n, ite_eq_right ht⟩

lemma trace_aux [DecidableEq α] (ord : c.Ordered b v)
    (s : Finset α) (x : α) (k : ℕ) (h : c.Rising b v (insert x s))
    (hx : ∀ z ∈ s, v x < v z)
    (hk : ∀ z ∈ s, ∀ d, c.Cross b x z d → k ≤ c.rank d) :
    ∃ (I : Finset δ) (V : ℕ → α), c.Walk b I V ∧ Set.range V = (↑(insert x s) : Set α) ∧
      (∀ e ∈ I, k ≤ c.rank e) ∧ ∀ n ≤ k, V n = x := by
  classical
  induction s using Finset.induction_on_min_value v generalizing x k with
  | empty =>
    refine ⟨∅, fun _ => x, ⟨by simp, by simp⟩, ?_, by simp, by simp⟩
    simp
  | insert y s hy hmin ih =>
    have hxy := hx y (mem_insert_self _ _)
    obtain ⟨d,hd⟩ := ord.step hxy
    have hkd := hk y (mem_insert_self _ _) d hd
    have hsub : insert y s ⊆ insert x (insert y s) := subset_insert _ _
    have hs : c.Rising b v (insert y s) := by
      intro i j z e f hi hj hz
      exact h (hsub hi) (hsub hj) (hsub hz)
    have hy' : ∀ z ∈ s, v y < v z := fun z hz =>
      lt_of_le_of_ne (hmin _ hz) (fun he => hy (ord.inj he ▸ hz))
    have step : ∀ z ∈ s, ∀ e, c.Cross b y z e → c.rank d + 1 ≤ c.rank e := by
      intro z hz e he
      exact h (mem_insert_self _ _) (hsub (mem_insert_self _ _))
        (hsub (mem_insert_of_mem hz)) hxy (hy' _ hz) hd he
    obtain ⟨J,U,hU,hu,hJ,hstart⟩ := ih y (c.rank d+1) hs hy' step
    refine ⟨insert d J, fun n => if n ≤ c.rank d then x else U n, ?_,
      extend_range hstart hu, ?_, ?_⟩
    · exact hU.extend (by rwa [hstart _ le_rfl]) hJ
    · intro e he
      rcases mem_insert.mp he with he | he
      · subst e; exact hkd
      · exact hkd.trans (Nat.le_of_succ_le (hJ _ he))
    · intro n hn
      exact ite_eq_left (hn.trans hkd)

theorem trace (ord : c.Ordered b v) {s : Finset α} (hs : s.Nonempty)
    (h : c.Rising b v s) :
    ∃ (I : Finset δ) (V : ℕ → α), c.Walk b I V ∧ Set.range V = (s : Set α) := by
  classical
  obtain ⟨x,hx,hmin⟩ := s.exists_min_image v hs
  have hf : ∀ z ∈ s.erase x, v x < v z := by
    intro z hz
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    exact lt_of_le_of_ne (hmin _ hz') (fun he => hne (ord.inj he.symm))
  obtain ⟨I,V,hV,hR,_⟩ := trace_aux ord (s.erase x) x 0
    (by rwa [insert_erase hx]) hf (fun _ _ _ _ => Nat.zero_le _)
  exact ⟨I,V,hV,by rwa [insert_erase hx] at hR⟩

end
end LowerHalf.Code

-- LowerHalf/Count.lean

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

-- LowerHalf/Layer.lean

/-! Binary constant-weight layers. -/
namespace LowerHalf
open Finset
noncomputable section

def weight {D : ℕ} (a : Bits D) (b : Bool) : ℕ := #{j | a j = b}

structure Layer (g D k : ℕ) where
  word : Bits g → Bits D
  inj : Function.Injective word
  ones : ∀ a, weight (word a) true = k

namespace Layer
variable {g D k : ℕ}

theorem exists_layer (hc : 2^g ≤ D.choose k) : Nonempty (Layer g D k) := by
  let t := powersetCard k (univ : Finset (Fin D))
  have hl : Fintype.card (Bits g) ≤ #t := by simpa [bits_card,t] using hc
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hl
  let u : Bits g → Bits D := fun x j => decide (j ∈ f x)
  have he (x : Bits g) : (univ.filter (fun j => u x j = true)) = f x := by
    ext j
    simp [u]
  refine ⟨u,?_,?_⟩
  · intro x y heq
    apply f.injective
    rw [← he x, ← he y,heq]
  · intro x
    unfold weight
    rw [he x]
    exact (mem_powersetCard.mp (hf ⟨x,rfl⟩)).2

def quota (D k : ℕ) (b : Bool) : ℕ := if b then k else D-k

theorem quota_sum (h : k ≤ D) : quota D k true + quota D k false = D := by
  simp [quota,h]

theorem counts (A : Layer g D k) (x : Bits g) (b : Bool) :
    weight (A.word x) b = quota D k b := by
  cases b
  · have h := (univ : Finset (Fin D)).card_filter_add_card_filter_not
      (fun j => A.word x j = true)
    have h' := A.ones x
    unfold weight at h' ⊢
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    change _ = D-k
    omega
  · exact A.ones _

theorem ordinary (g : ℕ) (h : g+32+1 ≤ 2^32) :
    Nonempty (Layer g (g+32) ((g+32)/2)) := by
  apply exists_layer
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 32)
  rw [← pow_add, Nat.add_comm 32 g, ← Nat.sum_range_choose]
  have hs := sum_le_card_nsmul (range (g+32+1)) (Nat.choose (g+32))
    ((g+32).choose ((g+32)/2)) (fun j _ => Nat.choose_le_middle _ _)
  rw [card_range, smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ h)

theorem skew_exists : Nonempty (Layer 94 100 41) := by
  apply exists_layer
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 41 ≤ 100)]
  decide

def skew : Layer 94 100 41 := Classical.choice skew_exists

/-- Complement one of the two short words, according to the early binary choice. -/
def special (side h : Bool) (x : Bits 94) : Bits 100 :=
  if side = h then skew.word x else fun j => !skew.word x j

theorem special_inj (side h : Bool) : Function.Injective (special side h) := by
  intro x y he
  apply skew.inj
  funext j
  have hh := congrFun he j
  by_cases hs : side = h <;> simpa [special,hs] using hh

def limit (side h b : Bool) : ℕ :=
  if (if side then b else !b) = h then 41 else 59

theorem special_count (side h : Bool) (x : Bits 94) (b : Bool) :
    weight (special side h x) b = limit side h b := by
  have ht := skew.counts x true
  have hf := skew.counts x false
  cases side <;> cases h <;> cases b <;>
    simp [special,limit,weight,quota] at ht hf ⊢ <;> assumption

theorem limit_sum (h b : Bool) : limit false h b + limit true h b = 100 := by
  cases h <;> cases b <;> decide

theorem limit_step (b : Bool) : limit false (!b) b + limit true b b = 82 := by
  cases b <;> decide

end Layer
end
end LowerHalf

-- LowerHalf/Calendar.lean

/-! Four consecutive groups of physical decisions, with a different angular order. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section

def G : ℕ := 1000000000
def D := G + 32
def M (t : ℕ) := G * t
def L (t : ℕ) := 18000 * M t
def F (t : ℕ) := 16811*t
def A (t : ℕ) := 1000*t

def mainLayer : Layer G D (D/2) := Classical.choice (Layer.ordinary G (by decide))

abbrev Mark (t : ℕ) := Fin (M t)
abbrev Front (t : ℕ) := Fin (F t)
abbrev After (t : ℕ) := Fin (A t)
abbrev Cut (t : ℕ) := Mark t ⊕ (Front t × Fin D) ⊕
  (Mark t × Bool × Fin 100) ⊕ (After t × Fin D)

variable {t : ℕ}

def early (i : Mark t) : Cut t := .inl i
def front (i : Front t) (j : Fin D) : Cut t := .inr (.inl (i,j))
def late (i : Mark t) (s : Bool) (j : Fin 100) : Cut t := .inr (.inr (.inl (i,s,j)))
def after (i : After t) (j : Fin D) : Cut t := .inr (.inr (.inr (i,j)))

def startF (i : Front t) := M t + G * i.val
def startL (i : Mark t) := 16812*M t + 188*i.val
def startA (i : After t) := 17000*M t + G*i.val

/-- Number of already known input bits at the beginning of each decision. -/
def start : Cut t → ℕ
  | .inl i => i.val
  | .inr (.inl (i,_)) => startF i
  | .inr (.inr (.inl (i,_))) => startL i
  | .inr (.inr (.inr (i,_))) => startA i

def price (d : Cut t) := L t - start d

def clock : Cut t → ℕ
  | .inl i => i.val
  | .inr (.inl (i,j)) => M t + D*i.val + j.val
  | .inr (.inr (.inl (i,s,j))) => M t + D*F t + 200*i.val + (if s then 100 else 0) + j.val
  | .inr (.inr (.inr (i,j))) => 201*M t + D*F t + D*i.val + j.val

def angle : Cut t → ℕ
  | .inl i => 201*i.val + 100
  | .inr (.inl (i,j)) => 201*M t + D*i.val + j.val
  | .inr (.inr (.inl (i,s,j))) => 201*i.val + (if s then 101 else 0) + j.val
  | .inr (.inr (.inr (i,j))) => 201*M t + D*F t + D*i.val + j.val

theorem earlier {d e : Cut t} (h : start d < start e) : clock d < clock e := by
  rcases d with i | ⟨i,j⟩ | ⟨i,s,j⟩ | ⟨i,j⟩ <;>
    rcases e with k | ⟨k,l⟩ | ⟨k,r,l⟩ | ⟨k,l⟩ <;>
    simp only [start, startF, startL, startA, clock, M, F, A, D, G] at h ⊢ <;>
    first | omega | (split_ifs <;> omega)

theorem angle_inj : Function.Injective (@angle t) := by
  rintro (i | ⟨i,j⟩ | ⟨i,s,j⟩ | ⟨i,j⟩) (k | ⟨k,l⟩ | ⟨k,r,l⟩ | ⟨k,l⟩) h <;>
    simp only [angle, M, F, A, D, G] at h <;>
    (try simp only [Sum.inl.injEq,Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]) <;>
    first | omega | ((try cases s) <;> (try cases r) <;> simp at h ⊢ <;> omega)

theorem clock_inj : Function.Injective (@clock t) := by
  rintro (i | ⟨i,j⟩ | ⟨i,s,j⟩ | ⟨i,j⟩) (k | ⟨k,l⟩ | ⟨k,r,l⟩ | ⟨k,l⟩) h <;>
    simp only [clock, M, F, A, D, G] at h <;>
    (try simp only [Sum.inl.injEq,Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]) <;>
    first | omega | ((try cases s) <;> (try cases r) <;> simp at h ⊢ <;> omega)

theorem cut_card (t : ℕ) : Fintype.card (Cut t) ≤ 2*L t := by
  unfold Cut
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  unfold Mark Front After
  repeat' rw [Fintype.card_prod]
  repeat' rw [Fintype.card_fin]
  rw [Fintype.card_bool]
  unfold L M F A D G
  omega

end
end LowerHalf.Calendar

-- LowerHalf/Input.lean

/-! Recovering the prefix from the physical binary decisions. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section

def get {n : ℕ} (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

def part {n : ℕ} (x : Bits n) (p d : ℕ) : Bits d := fun j => get x (p+j.val)

variable {t : ℕ}

def tiny (i : Mark t) (s : Bool) := startL i + (if s then 94 else 0)

def bit (x : Bits (L t)) : Cut t → Bool
  | .inl i => get x i.val
  | .inr (.inl (i,j)) => mainLayer.word (part x (startF i) G) j
  | .inr (.inr (.inl (i,s,j))) =>
      Layer.special s (get x i.val) (part x (tiny i s) 94) j
  | .inr (.inr (.inr (i,j))) => mainLayer.word (part x (startA i) G) j

lemma block {a k n d : ℕ} (hl : a ≤ k) (hu : k < a+d*n) (hd : 0 < d) :
    ∃ (i : Fin n) (j : Fin d), k = a + d*i.val + j.val := by
  have hi : (k-a)/d < n := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨⟨_,hi⟩, ⟨_,Nat.mod_lt (k-a) hd⟩, ?_⟩
  have h := Nat.div_add_mod (k-a) d
  dsimp only
  omega

lemma locate (k : ℕ) (hk : k < L t) :
    (∃ i : Mark t, k = i.val) ∨
    (∃ (i : Front t) (j : Fin G), k = startF i + j.val) ∨
    (∃ (i : Mark t) (s : Bool) (j : Fin 94), k = tiny i s + j.val) ∨
    (∃ (i : After t) (j : Fin G), k = startA i + j.val) := by
  by_cases h : k < M t
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  right
  by_cases h' : k < 16812*M t
  · left
    exact block (le_of_not_gt h) (by unfold F M G; unfold M G at h'; omega)
      (by decide : 0 < G)
  right
  by_cases h'' : k < 17000*M t
  · left
    obtain ⟨i,j,hj⟩ := block (n:=M t) (le_of_not_gt h') (by omega) (by decide : 0 < 188)
    by_cases hj' : j.val < 94
    · exact ⟨i,false,⟨j,hj'⟩,by simp [tiny,startL,hj]⟩
    · refine ⟨i,true,⟨j.val-94,by omega⟩,?_⟩
      simp only [tiny,startL,ite_true]
      omega
  · right
    exact block (le_of_not_gt h'') (by unfold A M G; unfold L M G at hk; omega)
      (by decide : 0 < G)

/-- All completed decisions determine the corresponding input bits. -/
lemma recover_prefix {x y : Bits (L t)} {a : ℕ}
    (h : ∀ d : Cut t, start d < a → bit x d = bit y d)
    (k : Fin (L t)) (hk : k.val < a) : x k = y k := by
  suffices hh : get x k.val = get y k.val by simpa [get] using hh
  rcases locate k.val k.isLt with ⟨i,hi⟩ | ⟨i,j,hj⟩ | ⟨i,s,j,hj⟩ | ⟨i,j,hj⟩
  · rw [hi]
    exact h (early i) (show i.val < a by omega)
  · have hh : mainLayer.word (part x (startF i) G) = mainLayer.word (part y (startF i) G) :=
      funext (fun z => h (front i z) (show startF i < a by omega))
    rw [hj]
    exact congrFun (mainLayer.inj hh) j
  · have hl : startL i < a := by unfold tiny at hj; omega
    have he : get x i.val = get y i.val :=
      h (early i) (show i.val < a by unfold startL at hl; omega)
    have hh : Layer.special s (get x i.val) (part x (tiny i s) 94) =
        Layer.special s (get y i.val) (part y (tiny i s) 94) :=
      funext (fun z => h (late i s z) hl)
    rw [he] at hh
    rw [hj]
    exact congrFun (Layer.special_inj s _ hh) j
  · have hh : mainLayer.word (part x (startA i) G) = mainLayer.word (part y (startA i) G) :=
      funext (fun z => h (after i z) (show startA i < a by omega))
    rw [hj]
    exact congrFun (mainLayer.inj hh) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover_prefix (a:=L t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Bits (L t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := part y (start d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < start d
    · exact recover_prefix (a:=start d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - start d < price d := by unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [part, Nat.add_sub_of_le (le_of_not_gt hk),get] using hh

end
end LowerHalf.Calendar

-- LowerHalf/Cost.lean

/-! Local costs in one interval of angular priorities. -/
namespace LowerHalf
open Finset
noncomputable section

variable {α δ : Type} {c : Code α δ} {b : Bool} {I : Finset δ} {V : ℕ → α} {n : ℕ}

def hits [DecidableEq δ] (I : Finset δ) (f : Fin n → δ) : ℕ := #{j | f j ∈ I}

/-- In a consecutive interval of angular ranks, if the physical times also
increase, every crossed bit still has its new value at the end of the interval. -/
lemma Code.Walk.interval [DecidableEq δ] (h : c.Walk b I V)
    (f : Fin n → δ) (l : ℕ) (hr : ∀ j, c.rank (f j) = l + j.val)
    (ht : ∀ j k, j.val < k.val → c.time (f j) < c.time (f k)) :
    hits I f ≤ weight (fun j => c.bit (V (l+n)) (f j)) b := by
  apply Finset.card_le_card
  intro j hj
  have hh := h.hit (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have rj := hr j
  have he := h.constant (l:=c.rank (f j)+1) (r:=l+n) (by omega) (f j)
  apply Eq.trans _ hh.2.1
  apply Eq.symm
  apply he
  intro e _ hl hu
  let k : Fin n := ⟨c.rank e - l, by omega⟩
  have hk : f k = e := c.priority (by rw [hr]; unfold k; dsimp; omega)
  rw [← hk]
  exact ht _ _ (by unfold k; dsimp; omega)

/-- A physically earlier bit is constant throughout such an interval. -/
lemma Code.Walk.fixed (h : c.Walk b I V)
    (f : Fin n → δ) (l : ℕ) (d : δ) (hr : ∀ j, c.rank (f j) = l + j.val)
    (ht : ∀ j, c.time d < c.time (f j)) :
    c.bit (V l) d = c.bit (V (l+n)) d := by
  apply h.constant (by omega)
  intro e _ hl hu
  let k : Fin n := ⟨c.rank e - l, by omega⟩
  have hk : f k = e := c.priority (by rw [hr]; unfold k; dsimp; omega)
  rw [← hk]
  exact ht _

namespace Calendar
open scoped Classical

def q (b : Bool) := Layer.quota D (D/2) b

theorem q_add : q true + q false = D := Layer.quota_sum (Nat.div_le_self _ _)

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Bits (L t)}
    (h : (tree t).Walk b S U)
include h

theorem front_bound (i : Front t) : hits S (front i) ≤ q b := by
  let l := 201*M t + D*i.val
  have h₀ := h.interval (front i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (M t + D*i.val))
  exact h₀.trans_eq (mainLayer.counts (part (U (l+D)) (startF i) G) b)

theorem after_bound (i : After t) : hits S (after i) ≤ q b := by
  let l := 201*M t + D*F t + D*i.val
  have h₀ := h.interval (after i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk l)
  exact h₀.trans_eq (mainLayer.counts (part (U (l+D)) (startA i) G) b)

def leftTip (i : Mark t) := 201*i.val + 100
def rightTip (i : Mark t) := 201*i.val + 101 + 100

theorem late_bound (i : Mark t) (s : Bool) :
    hits S (late i s) ≤ Layer.limit s
      (get (U (if s then rightTip i else leftTip i)) i.val) b := by
  let l := 201*i.val + (if s then 101 else 0)
  have h₀ := h.interval (late i s) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (M t + D*F t + 200*i.val + (if s then 100 else 0)))
  have he : (if s then rightTip i else leftTip i) = l+100 := by
    cases s <;> simp [rightTip,leftTip,l]
  rw [he]
  exact h₀.trans_eq (Layer.special_count s (get (U (l+100)) i.val)
    (part (U (l+100)) (tiny i s) 94) b)

theorem gate_fixed (i : Mark t) :
    get (U (leftTip i + 1)) i.val = get (U (rightTip i)) i.val := by
  have he := h.fixed (late i true) (201*i.val + 101) (early i)
    (fun _ => rfl) (by
      intro j
      change i.val < M t + D*F t + 200*i.val + 100 + j.val
      omega)
  exact he

theorem late_both (i : Mark t) :
    hits S (late i false) + hits S (late i true) ≤
      if early i ∈ S then 82 else 100 := by
  have hl := late_bound h i false
  have hr := late_bound h i true
  simp only [Bool.false_eq_true,ite_false,ite_true] at hl hr
  rw [← gate_fixed h i] at hr
  apply (Nat.add_le_add hl hr).trans
  split
  next hi =>
    have he := h.hit hi
    have hu : get (U (leftTip i)) i.val = !b := he.1
    have hv : get (U (leftTip i+1)) i.val = b := he.2.1
    rw [hu,hv,Layer.limit_step]
  next hi =>
    have he : U (leftTip i) = U (leftTip i+1) := h.rest _ (by
      intro e he hr
      have hh : e = early i := (tree t).priority hr
      exact hi (hh ▸ he))
    rw [he, Layer.limit_sum]

def H (i : Mark t) := L t - i.val
def W (i : Mark t) := L t - startL i

theorem pair_bound (i : Mark t) :
    (if early i ∈ S then H i else 0) +
      (hits S (late i false) + hits S (late i true)) * W i ≤ 100 * W i := by
  have hs : H i ≤ 18*W i := by unfold H W L startL; omega
  have h₁ := Nat.mul_le_mul_right (W i) (late_both h i)
  split_ifs at * <;> omega

end Calendar
end
end LowerHalf

-- LowerHalf/Budget.lean

/-! Adding up the block costs. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section
open scoped Classical

variable {t : ℕ}

def HF (i : Front t) := L t - startF i
def HA (i : After t) := L t - startA i

def bill (t : ℕ) (b : Bool) :=
  100 * (∑ i : Mark t, W i) + q b * ((∑ i : Front t, HF i) + (∑ i : After t, HA i))

lemma charge {n : ℕ} (S : Finset (Cut t)) (f : Fin n → Cut t) (u : ℕ) :
    (∑ j, if f j ∈ S then u else 0) = hits S f * u := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

lemma split_cost (S : Finset (Cut t)) :
    ∑ d ∈ S, price d =
      (∑ i : Mark t, ((if early i ∈ S then H i else 0) +
        (hits S (late i false) + hits S (late i true)) * W i)) +
      (∑ i : Front t, hits S (front i) * HF i) +
      (∑ i : After t, hits S (after i) * HA i) := by
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    rw [← sum_filter]
    congr 1
    ext x; simp
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i : Mark t, if early i ∈ S then H i else 0) +
    ((∑ i : Front t, ∑ j : Fin D, if front i j ∈ S then HF i else 0) +
    ((∑ i : Mark t, ((∑ j : Fin 100, if late i true j ∈ S then W i else 0) +
      (∑ j : Fin 100, if late i false j ∈ S then W i else 0))) +
    (∑ i : After t, ∑ j : Fin D, if after i j ∈ S then HA i else 0))) = _
  simp only [charge, Nat.add_mul, sum_add_distrib]
  omega

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  rw [split_cost, bill, Nat.mul_add, ← Nat.add_assoc, mul_sum, mul_sum, mul_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (sum_le_sum (fun i _ => pair_bound h i))
    (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (front_bound h i))))
    (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (after_bound h i)))

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+L t)+bill t true+bill t false

theorem total_le (t : ℕ) : total t ≤ 2*(1+3*L t) +
    200 * (∑ i : Mark t, W i) + D * ((∑ i : Front t, HF i) + (∑ i : After t, HA i)) := by
  rw [← q_add, Nat.add_mul]
  unfold total bill
  have h := cut_card t
  omega

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(L t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Calendar

-- LowerHalf/Arithmetic.lean

/-! Exact accounting and the strict improvement in the quadratic coefficient. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section

lemma staircase (n : ℕ) :
    (∑ i : Fin n, i.val) * 2 + n = n*n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, sum_range_id_mul_two]
  cases n
  · rfl
  · rw [Nat.succ_sub_one]; ring

lemma progression {n : ℕ} (u : Fin n → ℕ) (a z : ℕ) (h : ∀ i, u i + a*i.val = z) :
    2 * (∑ i, u i) + a*n*n = 2*n*z + a*n := by
  have he : (∑ i, u i) + a*(∑ i : Fin n, i.val) = n*z := by
    rw [mul_sum, ← sum_add_distrib, sum_congr rfl (fun i _ => h i), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
  have hh := congrArg (fun x => a*x) (staircase n)
  linarith only [he, hh]

lemma ordinary_front (t : ℕ) :
    2 * (∑ i : Front t, HF i) + G * F t * F t = 2 * F t * (17999*M t) + G*F t := by
  apply progression
  intro i
  have := i.isLt
  unfold HF L startF
  unfold F at this
  unfold M G
  omega

lemma ordinary_after (t : ℕ) :
    2 * (∑ i : After t, HA i) + G * A t * A t = 2 * A t * (1000*M t) + G*A t := by
  apply progression
  intro i
  have := i.isLt
  unfold HA L startA
  unfold A at this
  unfold M G
  omega

lemma paired (t : ℕ) :
    2 * (∑ i : Mark t, W i) + 188*M t*M t = 2*M t*(1188*M t) + 188*M t := by
  apply progression
  intro i
  unfold W L startL
  omega

/-- Rounding up N to the next admissible power of two is included in this bound. -/
theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    100000 * total (t+1) ≤ 49999 * L t ^ 2 := by
  have h₁ := ordinary_front (t+1)
  have h₂ := ordinary_after (t+1)
  have h₃ := paired (t+1)
  have h₄ := total_le (t+1)
  have h₅ := Nat.mul_le_mul_right t ht
  simp only [L, D, M, F, A, G] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,ht]

end
end LowerHalf.Calendar

-- LowerHalf/Statement.lean

/-! The ordinary, unrestricted, planar Erdős–Hammer minimum. -/
namespace LowerHalf
open Finset Filter
noncomputable section

/-- Nonvanishing determinant, with no restriction on the abscissae. -/
def NoThree (S : Set Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
    (y.2-x.2)*(z.1-y.1) ≠ (z.2-y.2)*(y.1-x.1)

theorem General.noThree {S : Set Point} (g : General S) : NoThree S := by
  have aux : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → y.1 < z.1 →
      (y.2-x.2)*(z.1-y.1) ≠ (z.2-y.2)*(y.1-x.1) := by
    intro x hx y hy z hz hxy hyz hh
    exact g.2 x hx y hy z hz hxy hyz
      ((div_eq_div_iff (sub_ne_zero.mpr hxy.ne.symm) (sub_ne_zero.mpr hyz.ne.symm)).mpr hh)
  intro x hx y hy z hz hxy hyz hxz h
  have a : x.1 ≠ y.1 := fun e => hxy (g.1 hx hy e)
  have b : y.1 ≠ z.1 := fun e => hyz (g.1 hy hz e)
  have c : x.1 ≠ z.1 := fun e => hxz (g.1 hx hz e)
  rcases lt_or_gt_of_ne a with a | a
  · rcases lt_or_gt_of_ne b with b | b
    · exact aux x hx y hy z hz a b h
    · rcases lt_or_gt_of_ne c with c | c
      · exact aux x hx z hz y hy c b (by linarith)
      · exact aux z hz x hx y hy c a (by linarith)
  · rcases lt_or_gt_of_ne c with c | c
    · exact aux y hy x hx z hz a c (by linarith)
    · rcases lt_or_gt_of_ne b with b | b
      · exact aux y hy z hz x hx b c (by linarith)
      · exact aux z hz y hy x hx b a (by linarith)

/-- Minimum number of subsets in convex position on n points in general position. -/
def counts (n : ℕ) : Set ℕ :=
  {z | ∃ P : Finset Point, #P = n ∧ NoThree (P : Set Point) ∧ #(polygons P) = z}

def f (n : ℕ) : ℕ := sInf (counts n)

/-- Ratio of the binary logarithm of f to the squared binary logarithm of n. -/
def ratio (n : ℕ) : ℝ := Real.log (f n) * Real.log 2 / (Real.log n)^2

lemma count_subset {n : ℕ} (P : Finset Point) (g : General (P : Set Point)) (h : n ≤ #P) :
    ∃ z ∈ counts n, z ≤ #(polygons P) := by
  obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq h
  have hno : NoThree (Q : Set Point) :=
    fun x hx y hy z hz => g.noThree x (hq hx) y (hq hy) z (hq hz)
  exact ⟨_,⟨Q,hc,hno,rfl⟩,card_le_card (polygons_mono hq)⟩

namespace Calendar

theorem sizes (n : ℕ) : ∃ t, L t ≤ Nat.log 2 n ∧ Nat.log 2 n < L (t+1) ∧ n ≤ 2^(L (t+1)) := by
  let t := Nat.log 2 n / L 1
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold t L M G
    omega
  · unfold t L M G; omega
  · have h : Nat.log 2 n + 1 ≤ L (t+1) := by unfold t L M G; omega
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) h)

theorem count_le (n : ℕ) : ∃ t, L t ≤ Nat.log 2 n ∧ Nat.log 2 n < L (t+1) ∧ (counts n).Nonempty ∧
    f n ≤ 2^(total (t+1)) := by
  obtain ⟨t,h₁,h₃,h₂⟩ := sizes n
  obtain ⟨P,hP,hg,hu⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (h₂.trans_eq hP.symm)
  exact ⟨t,h₁,h₃,⟨z,hz⟩,(Nat.sInf_le hz).trans (hz'.trans hu)⟩

end Calendar

open Calendar

theorem minimum_attained (n : ℕ) : f n ∈ counts n := by
  obtain ⟨_,_,_,hne,_⟩ := count_le n
  exact Nat.sInf_mem hne

theorem f_pos (n : ℕ) : 0 < f n := by
  obtain ⟨P,_,_,hp⟩ := minimum_attained n
  classical
  rw [← hp,card_pos]
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Extreme]⟩⟩

lemma combine {c A e k : ℕ} (h : c ≤ 2^A) (hk : k*A ≤ e) : c^k ≤ 2^e := by
  apply (Nat.pow_le_pow_left h k).trans
  rw [← pow_mul, Nat.mul_comm A]
  exact Nat.pow_le_pow_right (by decide) hk

/-- Finite integer bound, valid for every sufficiently large n. -/
theorem integer_upper {n : ℕ} (hn : L 1000000 ≤ Nat.log 2 n) :
    (f n)^100000 ≤ 2^(49999 * (Nat.log 2 n)^2) := by
  obtain ⟨t,hl,hu,_,h⟩ := count_le n
  have ht : 1000000 ≤ t := by
    unfold L M G at hn hu
    omega
  exact combine h ((margin t ht).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))



lemma log_integer {n z r k : ℕ} (hn : 1 < n) (hz : 0 < z) (hk : 0 < k)
    (h : z^k ≤ 2^(r*(Nat.log 2 n)^2)) :
    Real.log z * Real.log 2 / (Real.log n)^2 ≤ (r : ℝ) / k := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have h₁ : (z : ℝ)^k ≤ 2^(r*(Nat.log 2 n)^2) := by exact_mod_cast h
  have h₂ : (2 : ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow] at he
  have hs := Real.log_le_log (by positivity) h₂
  rw [Real.log_pow] at hs
  have ht := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ha := Real.log_pos hn'
  have hu := mul_le_mul_of_nonneg_right he ht.le
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (show (0:ℝ) ≤ r by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu,hv]

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (49999:ℝ)/100000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (L 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 100000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- In particular, the coefficient 1/2 is impossible. -/
theorem not_half : ¬ Tendsto ratio atTop (nhds ((1:ℝ)/2)) := by
  intro h
  have hg := (tendsto_order.mp h).1 ((49999:ℝ)/100000) (by norm_num)
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf

-- Masks/Binomial.lean

/-! A finite binomial lower bound, proved using the largest term. -/
namespace LowerHalf.Masks
open Finset

def term (a b m i : ℕ) :=
  ((a+b)*m).choose i * a^i * b^((a+b)*m-i)

lemma recurrence {a b m i : ℕ} (h : i < (a+b)*m) :
    term a b m (i+1) * ((i+1)*b) = term a b m i * (((a+b)*m-i)*a) := by
  let n := (a+b)*m
  have he : n-i = n-(i+1)+1 := by unfold n; omega
  unfold term
  change n.choose (i+1)*a^(i+1)*b^(n-(i+1))*((i+1)*b) =
    n.choose i*a^i*b^(n-i)*((n-i)*a)
  rw [pow_succ a, show b^(n-i) = b^(n-(i+1))*b by rw [he,pow_succ]]
  calc
    _ = n.choose (i+1)*(i+1) * (a^i*a*b^(n-(i+1))*b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma term_le (a b m : ℕ) (hb : 0 < b) (i : ℕ) (hi : i ≤ (a+b)*m) :
    term a b m i ≤ term a b m (a*m) := by
  have up : ∀ j ≤ a*m, ∀ k ≤ j, term a b m k ≤ term a b m j := by
    intro j hj
    induction j with
    | zero => intro k hk; rw [show k = 0 by omega]
    | succ j ih =>
      intro k hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · apply (ih (by omega) k (by omega)).trans
        apply Nat.le_of_mul_le_mul_right _ (show 0 < (j+1)*b by positivity)
        rw [recurrence (by rw [Nat.add_mul]; omega : j < (a+b)*m)]
        apply Nat.mul_le_mul_left
        calc
          _ ≤ a*m*b := Nat.mul_le_mul_right b hj
          _ = b*m*a := by ring
          _ ≤ _ := Nat.mul_le_mul_right a (by rw [Nat.add_mul]; omega)
      · exact le_rfl
  rcases le_total i (a*m) with hk | hk
  · exact up _ le_rfl _ hk
  induction i, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ i hik ih =>
    apply le_trans _ (ih (by omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*b by positivity)
    rw [recurrence (by omega : i < (a+b)*m)]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ b*m*a := Nat.mul_le_mul_right a (by rw [Nat.add_mul]; omega)
      _ = a*m*b := by ring
      _ ≤ _ := Nat.mul_le_mul_right b (by omega)

lemma peak (a b m : ℕ) (hb : 0 < b) :
    ((a+b)^(a+b))^m ≤ (((a+b)*m+1)*((a+b)*m).choose (a*m)) * (a^a*b^b)^m := by
  have h := sum_le_card_nsmul (range ((a+b)*m+1)) (term a b m)
    (term a b m (a*m)) (fun i hi => term_le a b m hb i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [card_range, Nat.nsmul_eq_mul] at h
  calc
    _ = ∑ i ∈ range ((a+b)*m+1), term a b m i := by
      rw [← pow_mul,add_pow]
      apply sum_congr rfl
      intro i _
      rw [Nat.cast_id]
      unfold term; ring
    _ ≤ _ := h
    _ = _ := by
      unfold term
      rw [show (a+b)*m-a*m = b*m by rw [Nat.add_mul]; omega,
        mul_pow, ← pow_mul, ← pow_mul]
      ring

set_option exponentiation.threshold 1024 in
theorem choose_cert (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 19 ≤ 16*c)
    (hsize : (a+b)*512 + 1 ≤ 2^19)
    (h : 2^c * (a^a*b^b)^32 ≤ ((a+b)^(a+b))^32) :
    2^(16*c-19) ≤ ((a+b)*512).choose (a*512) := by
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^19 by positivity)
    rw [← pow_add,Nat.add_sub_of_le hc]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (a^a*b^b)^512 by positivity)
    have h₀ := Nat.pow_le_pow_left h 16
    rw [mul_pow,← pow_mul, ← pow_mul, ← pow_mul,Nat.mul_comm c 16] at h₀
    exact h₀.trans ((peak a b 512 hb).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)))

end LowerHalf.Masks

-- Masks/Stock.lean

/-! Generating the required lists without using an asymptotic approximation. -/
namespace LowerHalf.Masks
open Finset

lemma bit_choices (n k : ℕ) :
    ∃ U : Finset (List Bool), #U = n.choose k ∧
      ∀ u ∈ U, u.length = n ∧ u.count true = k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨{[]},by simp,by simp⟩
    | succ k => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨{List.replicate (n+1) false}, by simp, by simp [List.count_replicate]⟩
    | succ k =>
      obtain ⟨U,hu,hU⟩ := ih k
      obtain ⟨V,hv,hV⟩ := ih (k+1)
      let A := U.image (List.cons true)
      let B := V.image (List.cons false)
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]
        rintro s hs ht
        obtain ⟨u,_,rfl⟩ := mem_image.mp hs
        obtain ⟨v,_,he⟩ := mem_image.mp ht
        cases he
      refine ⟨A ∪ B,?_,?_⟩
      · rw [card_union_of_disjoint hd, card_image_of_injective U (by simp [Function.Injective]),
          card_image_of_injective V (by simp [Function.Injective]),hu,hv,Nat.choose_succ_succ]
      · intro w hw
        rcases mem_union.mp hw with hx | hx
        · obtain ⟨u,h,rfl⟩ := mem_image.mp hx
          simp [(hU u h).1,(hU u h).2]
        · obtain ⟨v,h,rfl⟩ := mem_image.mp hx
          simp [(hV v h).1,(hV v h).2]

def ways : List ℕ → ℕ
  | [] => 1
  | x :: xs => (2*x+1)*ways xs

def mix (j : ℕ) : List Bool → List ℕ → List ℕ
  | [], _ => []
  | true :: u, s => j :: mix j u s
  | false :: u, x :: s => x :: mix j u s
  | false :: _, [] => []

lemma mix_spec (j : ℕ) (u : List Bool) (s : List ℕ)
    (hl : u.length = u.count true + s.length) (hj : ∀ i ∈ s, j < i) :
    (mix j u s).length = u.length ∧
    (mix j u s).sum = j * u.count true + s.sum ∧
    ways (mix j u s) = (2*j+1)^(u.count true)*ways s ∧
    (∀ i ∈ mix j u s, j ≤ i) ∧
    (mix j u s).map (fun i => i == j) = u ∧
    (mix j u s).filter (fun i => !(i == j)) = s := by
  induction u generalizing s with
  | nil =>
    have : s = [] := by simpa using hl.symm
    simp [this,mix,ways]
  | cons b u ih =>
    cases b
    · cases s with
      | nil =>
        simp only [List.length_cons,List.count_cons] at hl
        have := List.count_le_length (a:=true) (l:=u)
        simp at hl; omega
      | cons x s =>
        simp only [List.length_cons,List.count_cons] at hl
        have h₀ : j < x := hj x (by simp)
        have h₁ := ih s (by simp at hl; omega) (fun i hi => hj i (by simp [hi]))
        rcases h₁ with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
        have hn : (x == j) = false := by simp [h₀.ne.symm]
        simp only [mix, List.length_cons, List.count_cons, List.sum_cons, ways, List.map_cons,
          List.filter_cons,h₁,h₂,h₃,h₅,h₆,hn]
        simp [h₀.le,add_comm,add_left_comm,mul_left_comm]
        exact h₄
    · have h₁ := ih s (by simp at hl; omega) hj
      rcases h₁ with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
      simp [mix,ways,h₁,h₂,h₃,h₅,h₆,Nat.mul_add,pow_succ,
        mul_comm,mul_assoc,add_assoc,add_comm]
      exact h₄

def Stock (j n a p b : ℕ) : Prop :=
  ∃ S : Finset (List ℕ), 2^a ≤ #S ∧
    ∀ s ∈ S, s.length = n ∧ s.sum = p ∧ 2^b ≤ ways s ∧ ∀ i ∈ s, j ≤ i

theorem empty_stock (j : ℕ) : Stock j 0 0 0 0 := by
  exact ⟨{[]}, by simp, by simp [ways]⟩

lemma enlarge {j n a p b : ℕ} (h : Stock (j+1) n a p b) (m u v : ℕ)
    (hc : 2^u ≤ (m+n).choose m) (hv : 2^v ≤ (2*j+1)^m) :
    Stock j (m+n) (u+a) (j*m+p) (v+b) := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨U,hu,hU⟩ := bit_choices (m+n) m
  let f : List Bool × List ℕ → List ℕ := fun x => mix j x.1 x.2
  have aux (x) (hx : x ∈ U ×ˢ S) :
      (f x).length = m+n ∧ (f x).sum = j*m+p ∧ 2^(v+b) ≤ ways (f x) ∧
      (∀ i ∈ f x, j ≤ i) ∧
      ((f x).map (fun i => i == j), (f x).filter (fun i => !(i == j))) = x := by
    rcases x with ⟨u,s⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨hx,hy⟩ := hU _ h₁
    obtain ⟨hl,hh,hw,hm⟩ := hS _ h₂
    have H := mix_spec j u s (by rw [hx,hy,hl]) hm
    rw [hx,hy,hh] at H
    exact ⟨H.1,H.2.1,by
      change 2^(v+b) ≤ ways (mix j u s)
      rw [H.2.2.1,pow_add]
      exact Nat.mul_le_mul hv hw,H.2.2.2.1,Prod.ext H.2.2.2.2.1 H.2.2.2.2.2⟩
  have hinj : Set.InjOn f (↑(U ×ˢ S) : Set (List Bool × List ℕ)) := by
    intro x hx y hy he
    calc
      x = _ := (aux _ hx).2.2.2.2.symm
      _ = y := by rw [he]; exact (aux _ hy).2.2.2.2
  refine ⟨(U ×ˢ S).image f, ?_, ?_⟩
  · rw [card_image_of_injOn hinj,card_product,hu,pow_add]
    exact Nat.mul_le_mul hc hs
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := aux x hx
    exact ⟨h₁,h₂,h₃,h₄⟩

end LowerHalf.Masks

-- Masks/Certified.lean

/-! Exact parameters of the finite code used in the proof. -/
namespace LowerHalf.Masks

set_option exponentiation.threshold 1024 in
lemma add_symbol (j x y u v : ℕ) {a p b : ℕ}
    (h : Stock (j+1) (y*512) a p b)
    (hx : 0 < x) (hy : 0 < y) (hu : 19 ≤ 16*u)
    (hsize : (x+y)*512+1 ≤ 2^19)
    (hc : 2^u * (x^x*y^y)^32 ≤ ((x+y)^(x+y))^32)
    (hv : 2^v ≤ (2*j+1)^(x*32)) :
    Stock j ((x+y)*512) (16*u-19+a) (j*(x*512)+p) (16*v+b) := by
  have hc' := choose_cert x y u hx hy hu hsize hc
  rw [Nat.add_mul] at hc' ⊢
  apply enlarge h _ _ _ hc'
  have hv' := Nat.pow_le_pow_left hv 16
  rw [← pow_mul, ← pow_mul, Nat.mul_comm v 16, Nat.mul_assoc x] at hv'
  exact hv'

def nSym : ℕ := 512000
def nIndex : ℕ := 745984
def aBits : ℕ := 1217311
def bBits : ℕ := 752240
def span : ℕ := 3027968

set_option maxHeartbeats 1600000 in
set_option exponentiation.threshold 50000 in
theorem certified : Stock 0 nSym aBits nIndex bBits := by
  have h11 := enlarge (empty_stock 12) 512 0 2304
    (by rw [Nat.add_zero,Nat.choose_self]; decide) (by decide +kernel)
  have h10 := add_symbol 10 1 1 64 140 h11
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h9 := add_symbol 9 2 2 128 271 h10
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h8 := add_symbol 8 4 4 256 523 h9
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h7 := add_symbol 7 8 8 512 1000 h8
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h6 := add_symbol 6 15 16 991 1776 h7
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h5 := add_symbol 5 28 31 1884 3099 h6
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := add_symbol 4 52 59 3541 5274 h5
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := add_symbol 3 95 111 6563 8534 h4
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := add_symbol 2 167 206 11841 12408 h3
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := add_symbol 1 273 373 20313 13846 h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h0 := add_symbol 0 354 646 30002 0 h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h0

end LowerHalf.Masks

-- Masks/Words.lean

/-! The two binary strings of a block. -/
namespace LowerHalf.Masks
open Finset

def markDigit (j : ℕ) := List.replicate (2*j+2) true ++ [false]

def mask : List ℕ → List Bool
  | [] => []
  | j :: s => markDigit j ++ mask s

def run (j z : ℕ) : List Bool :=
  List.replicate z true ++ [false] ++ List.replicate (2*j-z) true

def digit (j z : ℕ) := run j z ++ [false,false]

def choices : List ℕ → Finset (List Bool)
  | [] => {[]}
  | j :: s => (range (2*j+1) ×ˢ choices s).image (fun x => digit j x.1 ++ x.2)

lemma mem_choices {j : ℕ} {s : List ℕ} {w : List Bool} :
    w ∈ choices (j::s) ↔ ∃ z ≤ 2*j, ∃ v ∈ choices s, digit j z ++ v = w := by
  simp only [choices,mem_image,Prod.exists,mem_product,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨z,v,⟨hz,hv⟩,he⟩
    exact ⟨z,hz,v,hv,he⟩
  · rintro ⟨z,hz,v,hv,he⟩
    exact ⟨z,v,⟨hz,hv⟩,he⟩

lemma unary {i j : ℕ} {x y : List Bool}
    (he : List.replicate i true ++ false :: x = List.replicate j true ++ false :: y) :
    i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ] at he ⊢
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at he
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
      exact congrArg Nat.succ (ih he.2)

lemma mask_inj : Function.Injective mask := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons j t =>
      have := congrArg List.length h
      simp [mask,markDigit] at this
  | cons i s ih =>
    intro t h
    cases t with
    | nil =>
      have := congrArg List.length h
      simp [mask,markDigit] at this
    | cons j t =>
      simp only [mask,markDigit,List.append_assoc,List.singleton_append] at h
      have hh := unary h
      have hij : i = j := by omega
      subst j
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      exact congrArg _ (ih h)

lemma choices_card (s : List ℕ) : #(choices s) = ways s := by
  induction s with
  | nil => simp [choices,ways]
  | cons j s ih =>
    have hinj : Function.Injective (fun x : ℕ × List Bool => digit j x.1 ++ x.2) := by
      rintro ⟨z,x⟩ ⟨w,y⟩ h
      simp only [digit,run,List.append_assoc,List.singleton_append] at h
      have hh := unary h
      subst w
      simp at h
      exact congrArg _ h
    rw [choices,card_image_of_injective _ hinj,card_product,card_range,ih,ways]

@[simp] lemma mask_length (s : List ℕ) :
    (mask s).length = 2*s.sum + 3*s.length := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp only [mask,markDigit,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,List.sum_cons,ih]
    omega

lemma digit_data {j z : ℕ} (h : z ≤ 2*j) :
    (digit j z).length = 2*j+3 ∧ (digit j z).count true = 2*j ∧
    (digit j z).count false = 3 := by
  simp [digit,run,List.count_replicate]
  omega

lemma choice_data {s : List ℕ} {w : List Bool} (h : w ∈ choices s) :
    w.length = 2*s.sum + 3*s.length ∧ w.count true = 2*s.sum ∧
    w.count false = 3*s.length := by
  induction s generalizing w with
  | nil => simp [choices] at h; subst w; simp
  | cons j s ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := mem_choices.mp h
    obtain ⟨a,b,c⟩ := digit_data hz
    obtain ⟨d,e,f⟩ := ih hv
    simp only [List.length_append,List.count_append,List.sum_cons,List.length_cons,a,b,c,d,e,f]
    omega

end LowerHalf.Masks

-- Masks/Separation.lean

/-! A difference of masks forces a gap of two in the expanded prefixes. -/
namespace LowerHalf.Masks
open Finset

lemma mask_start (j : ℕ) (s : List ℕ) {i : ℕ} (h : i < 2*j+2) :
    (mask (j::s))[i]? = some true := by
  rw [mask,markDigit,List.append_assoc,List.getElem?_append_left (by simpa using h)]
  exact List.getElem?_replicate_of_lt h

lemma mask_end (j : ℕ) (s : List ℕ) :
    (mask (j::s))[2*j+2]? = some false := by
  rw [mask,markDigit,List.append_assoc,List.getElem?_append_right (by simp)]
  simp

lemma mask_next (j : ℕ) (s : List ℕ) (i : ℕ) :
    (mask (j::s))[2*j+3+i]? = (mask s)[i]? := by
  have he : (markDigit j).length = 2*j+3 := by simp [markDigit, Nat.add_assoc]
  rw [mask,List.getElem?_append_right (by omega),he,Nat.add_sub_cancel_left]

lemma gap_end {j k : ℕ} (hjk : j < k) {z v : ℕ} (hz : z ≤ 2*j) (hv : v ≤ 2*k)
    (u w : List Bool) :
    ((digit j z ++ u).take (2*j+3)).count true + 2 ≤
      ((digit k v ++ w).take (2*j+3)).count true := by
  have hj := digit_data hz
  have hh : (run k v).length = 2*k+1 := by simp [run]; omega
  have hl : 2*j+3 ≤ (run k v).length := by omega
  rw [List.take_left' hj.1, hj.2.1,digit,List.append_assoc,List.take_append_of_le_length hl]
  have hsum : ∀ a : List Bool, a.count true + a.count false = a.length := by
    intro a
    induction a with
    | nil => rfl
    | cons b s ih => cases b <;> simp <;> omega
  have h₁ := hsum ((run k v).take (2*j+3))
  rw [List.length_take,min_eq_left hl] at h₁
  have h₂ : (run k v).count false = 1 := by simp [run, List.count_replicate]
  have h₃ := congrArg (List.count false) (List.take_append_drop (2*j+3) (run k v))
  rw [List.count_append,h₂] at h₃
  omega

theorem mask_gap {s t : List ℕ} {u w : List Bool} (hu : u ∈ choices s)
    (hw : w ∈ choices t) {i : ℕ} (h₀ : (mask s)[i]? = some false)
    (h₁ : (mask t)[i]? = some true)
    (he : ∀ z < i, (mask s)[z]? = (mask t)[z]?) :
    (u.take (i+1)).count true + 2 ≤ (w.take (i+1)).count true := by
  induction s generalizing t u w i with
  | nil => simp [mask] at h₀
  | cons j s ih =>
    cases t with
    | nil => simp [mask] at h₁
    | cons k t =>
      obtain ⟨z,hz,u',hu',rfl⟩ := mem_choices.mp hu
      obtain ⟨v,hv,w',hw',rfl⟩ := mem_choices.mp hw
      have hi : 2*j+2 ≤ i := by
        by_contra! h
        rw [mask_start j s h] at h₀
        contradiction
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have heq : i = 2*j+2 := by
          by_contra h
          have hg := he (2*j+2) (by omega)
          rw [mask_end,mask_start k t (by omega)] at hg
          contradiction
        rw [heq]
        exact gap_end hjk hz hv u' w'
      · subst k
        have hne : i ≠ 2*j+2 := by
          rintro rfl
          rw [mask_end] at h₁
          contradiction
        let r := i - (2*j+3)
        have hi' : i = 2*j+3+r := by unfold r; omega
        rw [hi',mask_next] at h₀ h₁
        have htail : ∀ z < r, (mask s)[z]? = (mask t)[z]? := by
          intro z hh
          rw [← mask_next j s,← mask_next j t]
          exact he _ (by omega)
        have hind := ih hu' hw' h₀ h₁ htail
        have hx := digit_data hz
        have hy := digit_data hv
        have step {a : List Bool} (hs : a.length = 2*j+3) (b : List Bool) :
            (a ++ b).take (i+1) = a ++ b.take (r+1) := by
          rw [show i+1 = a.length + (r+1) by omega,List.take_length_add_append]
        rw [step hx.1,step hy.1,List.count_append,List.count_append,hx.2.1,hy.2.1]
        omega
      · have hg := he (2*k+2) (by omega)
        rw [mask_start j s (by omega),mask_end] at hg
        contradiction

end LowerHalf.Masks

-- Masks/Alphabet.lean

/-! Encoding ordinary input bits into masks and expansions. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

abbrev Str (n : ℕ) := Fin n → Bool

def readAt (s : List Bool) (i : ℕ) := s[i]?.getD false

lemma read_some {s : List Bool} {i : ℕ} (hi : i < s.length) :
    s[i]? = some (readAt s i) := by
  simp [readAt,List.getElem?_eq_getElem hi]

lemma read_ext {s t : List Bool} {n : ℕ} (hs : s.length = n) (ht : t.length = n)
    (h : ∀ i : Fin n, readAt s i = readAt t i) : s = t := by
  apply List.ext_getElem (hs.trans ht.symm)
  intro i hi hj
  simpa only [readAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    using h ⟨i,hi.trans_eq hs⟩

lemma read_prefix {s t : List Bool} {n : ℕ} (hs : n ≤ s.length) (ht : n ≤ t.length)
    (h : ∀ i < n, readAt s i = readAt t i) : s.take n = t.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one,List.take_add_one, ih (by omega) (by omega) (fun i hi => h i (by omega)),
        read_some hs,read_some ht,h n (by omega)]

lemma weight_next {s : List Bool} {i : ℕ} (h : i < s.length) (b : Bool) :
    (s.take (i+1)).count b = (s.take i).count b + (if readAt s i = b then 1 else 0) := by
  rw [List.take_add_one,read_some h,List.count_append]
  simp [List.count_cons]

lemma bool_total {s : List Bool} {i : ℕ} (h : i ≤ s.length) :
    (s.take i).count true + (s.take i).count false = i := by
  have aux (w : List Bool) : w.count true + w.count false = w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp <;> omega
  rw [aux,List.length_take_of_le h]

structure Alphabet where
  lists : Str aBits → List ℕ
  texts : Str aBits → Str bBits → List Bool
  li : Function.Injective lists
  ti : ∀ x, Function.Injective (texts x)
  len : ∀ x, (lists x).length = nSym
  index : ∀ x, (lists x).sum = nIndex
  ok : ∀ x y, texts x y ∈ choices (lists x)

theorem alphabet_exists : Nonempty Alphabet := by
  obtain ⟨S,hS,hs⟩ := certified
  have hcard (a) : Fintype.card (Str a) = 2^a := by simp [Str]
  obtain ⟨j,hj⟩ := Function.Embedding.exists_of_card_le_finset
    ((hcard aBits).le.trans hS)
  have he (x : Str aBits) : ∃ k : Str bBits ↪ List Bool, Set.range k ⊆ ↑(choices (j x)) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [hcard,choices_card]
    exact (hs _ (hj ⟨x,rfl⟩)).2.2.1
  choose k hk using he
  exact ⟨⟨j,fun x => k x,j.injective, fun x => (k x).injective,
    fun x => (hs _ (hj ⟨x,rfl⟩)).1, fun x => (hs _ (hj ⟨x,rfl⟩)).2.1,
    fun x y => hk x ⟨y,rfl⟩⟩⟩

def book := Classical.choice alphabet_exists

def word (x : Str aBits) (y : Str bBits) := book.texts x y
def marks (x : Str aBits) := mask (book.lists x)
def bound (b : Bool) : ℕ := if b then 2*nIndex else 3*nSym

lemma marks_len (x) : (marks x).length = span := by
  rw [marks,mask_length,book.len,book.index]; rfl

lemma word_len (x y) : (word x y).length = span := by
  rw [word,(choice_data (book.ok x y)).1,book.len,book.index]; rfl

lemma word_count (x y b) : (word x y).count b = bound b := by
  have h := choice_data (book.ok x y)
  cases b
  · rw [word,h.2.2,book.len]; rfl
  · rw [word,h.2.1,book.index]; rfl

lemma marks_ext {x x' : Str aBits}
    (h : ∀ i : Fin span, readAt (marks x) i = readAt (marks x') i) : x = x' :=
  book.li (mask_inj (read_ext (marks_len _) (marks_len _) h))

lemma word_ext {x : Str aBits} {y y' : Str bBits}
    (h : ∀ i : Fin span, readAt (word x y) i = readAt (word x y') i) : y = y' :=
  book.ti x (read_ext (word_len _ _) (word_len _ _) h)

lemma advance {x x' : Str aBits} {y y' : Str bBits} (b : Bool) (i : Fin span)
    (h₀ : readAt (marks x) i = !b) (h₁ : readAt (marks x') i = b)
    (hp : ∀ k : Fin span, k.val < i.val → readAt (marks x) k = readAt (marks x') k) :
    ((word x y).take (i.val+1)).count b + 2 ≤ ((word x' y').take (i.val+1)).count b := by
  have hm (x) : i.val < (marks x).length := by rw [marks_len]; exact i.isLt
  have he : ∀ z < i.val, (marks x)[z]? = (marks x')[z]? := by
    intro z hz
    rw [read_some (hz.trans (hm x)),read_some (hz.trans (hm x'))]
    exact congrArg some (hp ⟨z,hz.trans i.isLt⟩ hz)
  have ha := read_some (hm x)
  have hb := read_some (hm x')
  rw [h₀] at ha
  rw [h₁] at hb
  cases b
  · have hh := mask_gap (book.ok x' y') (book.ok x y) hb ha (fun _ hz => (he _ hz).symm)
    have h₃ := bool_total (s:=word x y) (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    have h₄ := bool_total (s:=word x' y') (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    unfold word at h₃ h₄ ⊢
    omega
  · exact mask_gap (book.ok x y) (book.ok x' y') ha hb he

end
end LowerHalf.Masks

-- Masks/Timing.lean

/-! Three rounds with 16t, 4t, t paired blocks, then t ordinary blocks. -/
namespace LowerHalf.Masks
open Finset

def gBits : ℕ := 287169
def gWidth : ℕ := gBits + 32
def bWidth : ℕ := bBits + 32
def stride : ℕ := 7000000
def size (t : ℕ) := 64*t*bBits

abbrev PairId (t : ℕ) := Fin (21*t)
abbrev Cut (t : ℕ) := (PairId t × Fin span) ⊕ (PairId t × Fin gWidth) ⊕
  (PairId t × Fin span) ⊕ (Fin t × Fin bWidth)
variable {t : ℕ}
def headAt (i : PairId t) (j : Fin span) : Cut t := .inl (i,j)
def fillAt (i : PairId t) (j : Fin gWidth) : Cut t := .inr (.inl (i,j))
def bodyAt (i : PairId t) (j : Fin span) : Cut t := .inr (.inr (.inl (i,j)))
def tailAt (i : Fin t) (j : Fin bWidth) : Cut t := .inr (.inr (.inr (i,j)))

def pos (i : PairId t) :=
  if i.val < 16*t then i.val else if i.val < 20*t then i.val+8*t else i.val+10*t

def early (i : PairId t) := 2*pos i
def late (i : PairId t) := 32*t + pos i
def last (i : Fin t) := 63*t + i.val

def start : Cut t → ℕ
  | .inl (i,_) => early i
  | .inr (.inl (i,_)) => early i
  | .inr (.inr (.inl (i,_))) => late i
  | .inr (.inr (.inr (i,_))) => last i

def subrank : Cut t → ℕ
  | .inl (_,j) => 2*j.val+1
  | .inr (.inl (_,j)) => 2*span+j.val
  | .inr (.inr (.inl (_,j))) => 2*j.val
  | .inr (.inr (.inr (_,j))) => j.val

def owner : Cut t → ℕ
  | .inl (i,_) => i.val
  | .inr (.inl (i,_)) => i.val
  | .inr (.inr (.inl (i,_))) => i.val
  | .inr (.inr (.inr (i,_))) => 21*t+i.val

def clock (d : Cut t) := stride * start d + subrank d
def angle (d : Cut t) := stride * owner d + subrank d
def off (d : Cut t) := start d * bBits
def price (d : Cut t) := size t - off d

lemma small (d : Cut t) : subrank d < stride := by
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    (have hj := j.isLt) <;>
    simp only [subrank,stride,span,gWidth,bWidth,gBits,bBits] at hj ⊢ <;> omega

lemma earlier {d e : Cut t} (h : off d < off e) : clock d < clock e := by
  have hd := small d
  unfold clock stride
  unfold off bBits at h
  unfold stride at hd
  omega

lemma first_pair (i : PairId t) : early i + 2 ≤ late i := by
  unfold early late pos
  split_ifs <;> omega

lemma pos_inj (i k : PairId t) (h : pos i = pos k) : i = k := by
  apply Fin.ext
  unfold pos at h
  split_ifs at h <;> omega

lemma angle_inj : Function.Injective (@angle t) := by
  intro d e h
  have hs := small d
  have ht := small e
  unfold angle stride at h
  unfold stride at hs ht
  have h₁ : owner d = owner e := by omega
  have h₂ : subrank d = subrank e := by omega
  clear h hs ht
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    rcases e with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ <;>
    simp only [owner,subrank,span] at h₁ h₂ <;>
    (try simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]) <;> omega

lemma clock_inj : Function.Injective (@clock t) := by
  intro d e h
  have hs := small d
  have ht := small e
  unfold clock stride at h
  unfold stride at hs ht
  have h₁ : start d = start e := by omega
  have h₂ : subrank d = subrank e := by omega
  apply angle_inj
  unfold angle
  rw [h₂]
  suffices hh : owner d = owner e by rw [hh]
  clear h hs ht
  rcases d with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    rcases e with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ <;>
    simp only [start,early,late,last,subrank,span] at h₁ h₂ <;>
    simp only [owner] <;>
    first | omega | exact congrArg Fin.val (pos_inj i k (by omega)) |
      (unfold pos at h₁; split_ifs at h₁ <;> omega)

lemma cut_card (t : ℕ) : Fintype.card (Cut t) ≤ 4*size t := by
  unfold Cut
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  unfold PairId
  repeat' rw [Fintype.card_prod]
  repeat' rw [Fintype.card_fin]
  unfold size gWidth bWidth span gBits bBits
  omega

lemma interval_cover (l : ℕ) (hl : l < 64*t) :
    (∃ i : PairId t, early i ≤ l ∧ l < early i + 2) ∨
    (∃ i : PairId t, l = late i) ∨ (∃ i : Fin t, l = last i) := by
  by_cases h₁ : l < 32*t
  · left
    refine ⟨⟨l/2, by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₂ : l < 48*t
  · right; left
    refine ⟨⟨l-32*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  by_cases h₃ : l < 56*t
  · left
    refine ⟨⟨l/2-8*t,by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₄ : l < 60*t
  · right; left
    refine ⟨⟨l-40*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  by_cases h₅ : l < 62*t
  · left
    refine ⟨⟨l/2-10*t,by omega⟩, ?_⟩
    unfold early pos; dsimp only; split_ifs <;> omega
  by_cases h₆ : l < 63*t
  · right; left
    refine ⟨⟨l-42*t,by omega⟩, ?_⟩
    unfold late pos; dsimp only; split_ifs <;> omega
  · right; right
    refine ⟨⟨l-63*t,by omega⟩, ?_⟩
    unfold last; dsimp only; omega

end LowerHalf.Masks

-- Masks/Messages.lean

/-! The physical bits recover every earlier input symbol. -/
namespace LowerHalf.Masks
open Finset
open LowerHalf.Calendar (part)
noncomputable section

def G : Layer gBits gWidth (gWidth/2) := Classical.choice (Layer.ordinary gBits (by decide))
def B : Layer bBits bWidth (bWidth/2) := Classical.choice (Layer.ordinary bBits (by decide))

variable {t : ℕ}

def fstBit (i : PairId t) := early i * bBits
def sndBit (i : PairId t) := late i * bBits
def endBit (i : Fin t) := last i * bBits

def listIn (x : Str (size t)) (i : PairId t) := part x (fstBit i) aBits
def fillIn (x : Str (size t)) (i : PairId t) := part x (fstBit i + aBits) gBits
def placeIn (x : Str (size t)) (i : PairId t) := part x (sndBit i) bBits
def tailIn (x : Str (size t)) (i : Fin t) := part x (endBit i) bBits

def bit (x : Str (size t)) : Cut t → Bool
  | .inl (i,j) => readAt (marks (listIn x i)) j
  | .inr (.inl (i,j)) => G.word (fillIn x i) j
  | .inr (.inr (.inl (i,j))) => readAt (word (listIn x i) (placeIn x i)) j
  | .inr (.inr (.inr (i,j))) => B.word (tailIn x i) j

lemma prior (i : PairId t) : fstBit i < sndBit i := by
  have hh := first_pair i
  unfold fstBit sndBit bBits; omega

lemma locate (k : ℕ) (hk : k < size t) :
    (∃ i : PairId t, ∃ j : Fin aBits, k = fstBit i + j.val) ∨
    (∃ i : PairId t, ∃ j : Fin gBits, k = fstBit i + aBits + j.val) ∨
    (∃ i : PairId t, ∃ j : Fin bBits, k = sndBit i + j.val) ∨
    (∃ i : Fin t, ∃ j : Fin bBits, k = endBit i + j.val) := by
  have hl : k / bBits < 64*t := by unfold size bBits at hk; unfold bBits; omega
  rcases interval_cover _ hl with ⟨i,h₁,h₂⟩ | ⟨i,h₁⟩ | ⟨i,h₁⟩
  · have hh : fstBit i ≤ k ∧ k < fstBit i + aBits + gBits := by
      unfold bBits at h₁ h₂; unfold fstBit bBits aBits gBits; omega
    by_cases hn : k < fstBit i + aBits
    · exact .inl ⟨i,⟨k-fstBit i,by omega⟩,by dsimp only; omega⟩
    · right; left
      exact ⟨i,⟨k-(fstBit i+aBits),by omega⟩, by dsimp only; omega⟩
  · right; right; left
    have hh : sndBit i ≤ k ∧ k < sndBit i + bBits := by
      unfold bBits at h₁; unfold sndBit bBits; omega
    exact ⟨i,⟨k-sndBit i,by omega⟩,by dsimp only; omega⟩
  · right; right; right
    have hh : endBit i ≤ k ∧ k < endBit i + bBits := by
      unfold bBits at h₁; unfold endBit bBits; omega
    exact ⟨i,⟨k-endBit i,by omega⟩,by dsimp only; omega⟩

lemma recover {x y : Str (size t)} {a : ℕ}
    (h : ∀ d : Cut t, off d < a → bit x d = bit y d)
    (k : Fin (size t)) (hk : k.val < a) : x k = y k := by
  have first (i : PairId t) (ha : fstBit i < a) : listIn x i = listIn y i :=
    marks_ext (fun j => h (headAt i j) ha)
  suffices hh : Calendar.get x k.val = Calendar.get y k.val by simpa [Calendar.get] using hh
  rcases locate k.val k.isLt with ⟨i,j,hj⟩ | ⟨i,j,hj⟩ | ⟨i,j,hj⟩ | ⟨i,j,hj⟩
  · rw [hj]
    exact congrFun (first i (by omega)) j
  · have hh : G.word (fillIn x i) = G.word (fillIn y i) :=
      funext (fun z => h (fillAt i z) (show fstBit i < a by omega))
    rw [hj]
    exact congrFun (G.inj hh) j
  · have hl : sndBit i < a := by omega
    have he := first i ((prior i).trans hl)
    have hh : ∀ z : Fin span, readAt (word (listIn x i) (placeIn x i)) z =
        readAt (word (listIn y i) (placeIn y i)) z := fun z => h (bodyAt i z) hl
    rw [he] at hh
    rw [hj]
    exact congrFun (word_ext hh) j
  · have hh : B.word (tailIn x i) = B.word (tailIn y i) :=
      funext (fun z => h (tailAt i z) (show endBit i < a by omega))
    rw [hj]
    exact congrFun (B.inj hh) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover (a:=size t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Str (size t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := part y (off d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < off d
    · exact recover (a:=off d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - off d < price d := by unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [part, Nat.add_sub_of_le (le_of_not_gt hk), Calendar.get] using hh

end
end LowerHalf.Masks

-- Masks/Potential.lean

/-! Charge two units at each mask edge and one at each expansion edge. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Str (size t)} {b : Bool}

def base (i : PairId t) := stride * i.val
def tape (i : PairId t) (x : Str (size t)) := word (listIn x i) (placeIn x i)
def level (i : PairId t) (b : Bool) (x : Str (size t)) (k : ℕ) :=
  ((tape i x).take k).count b

lemma tape_len (i : PairId t) (x : Str (size t)) : (tape i x).length = span :=
  word_len _ _

lemma missing (h : (tree t).Walk b S U) (d : Cut t) (hd : d ∉ S) :
    U (angle d) = U (angle d+1) := by
  apply h.rest
  intro e he heq
  have hh : e = d := (tree t).priority heq
  exact hd (hh ▸ he)

lemma at_body (h : (tree t).Walk b S U) (i : PairId t) (j : Fin span) :
    level i b (U (base i + 2*j.val)) j.val + (if bodyAt i j ∈ S then 1 else 0) ≤
      level i b (U (base i + 2*j.val + 1)) (j.val+1) := by
  let x := U (base i + 2*j.val)
  let y := U (base i + 2*j.val + 1)
  have hy : j.val < (tape i y).length := by rw [tape_len]; exact j.isLt
  have hx : j.val < (tape i x).length := by rw [tape_len]; exact j.isLt
  change level i b x j.val + _ ≤ level i b y (j.val+1)
  unfold level
  rw [weight_next hy]
  split
  next hj =>
    have hc : (tree t).Cross b x y (bodyAt i j) := h.hit hj
    have hh : readAt (tape i y) j.val = b := hc.2.1
    have hp : (tape i x).take j.val = (tape i y).take j.val := by
      apply read_prefix hx.le hy.le
      intro k hk
      apply hc.2.2 (bodyAt i ⟨k,hk.trans j.isLt⟩)
      change stride * late i + 2*k < stride*late i + 2*j.val
      omega
    rw [hh,hp,ite_eq_left (by rfl : b = b)]
  next hj =>
    have hxy : x = y := missing h _ hj
    rw [hxy]
    exact Nat.le_add_right _ _

lemma at_head (h : (tree t).Walk b S U) (i : PairId t) (j : Fin span) :
    level i b (U (base i + 2*j.val + 1)) (j.val+1) +
        (if headAt i j ∈ S then 2 else 0) ≤
      level i b (U (base i + 2*(j.val+1))) (j.val+1) := by
  rw [show base i + 2*(j.val+1) = base i + (2*j.val+1) + 1 by omega,
    Nat.add_assoc (base i) (2*j.val) 1]
  split
  next hj =>
    have hc := h.hit hj
    apply advance b j hc.1 hc.2.1
    intro k hk
    apply hc.2.2 (headAt i k)
    change stride * early i + (2*k.val+1) < stride*early i + (2*j.val+1)
    omega
  next hj =>
    have hh : U (base i + (2*j.val+1)) = U (base i + (2*j.val+1)+1) := missing h _ hj
    rw [hh,Nat.add_zero]

lemma telescope {n : ℕ} (a : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ i : Fin n, g i.val + a i ≤ g (i.val+1)) :
    ∑ i, a i ≤ g n := by
  let v : ℕ → ℕ := fun i => if hi : i < n then a ⟨i,hi⟩ else 0
  have he : ∀ i : Fin n, a i = v i.val := by intro i; simp [v]
  rw [sum_congr rfl (fun i _ => he i), Fin.sum_univ_eq_sum_range v]
  have aux : ∀ m ≤ n, ∑ i ∈ range m, v i ≤ g m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h₀ := h ⟨m,hm⟩
      rw [show v m = a ⟨m,hm⟩ by simp [v,show m < n from hm]]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans h₀
  exact aux _ le_rfl

lemma sum_hits {n : ℕ} (S : Finset (Cut t)) (f : Fin n → Cut t) (p : ℕ) :
    ∑ j, (if f j ∈ S then p else 0) = hits S f * p := by
  let _ : DecidablePred (fun j => f j ∈ S) := fun j => Finset.decidableMem (f j) S
  refine (Finset.sum_filter (s := univ) (fun j => f j ∈ S) (fun _ => p)).symm.trans ?_
  rw [sum_const, smul_eq_mul]
  rfl

theorem pair_rise (h : (tree t).Walk b S U) (i : PairId t) :
    hits S (bodyAt i) + hits S (headAt i) * 2 ≤ bound b := by
  let g (k : ℕ) := level i b (U (base i + 2*k)) k
  let a (j : Fin span) :=
    (if bodyAt i j ∈ S then 1 else 0) + (if headAt i j ∈ S then 2 else 0)
  have hs : ∀ j : Fin span, g j.val + a j ≤ g (j.val+1) := by
    intro j
    unfold g a
    have h₁ := at_body h i j
    have h₂ := at_head h i j
    omega
  have hu := telescope a g hs
  unfold g a level at hu
  rw [sum_add_distrib, sum_hits S (bodyAt i) 1,sum_hits S (headAt i) 2,
    Nat.mul_one, List.take_of_length_le (tape_len _ _).le] at hu
  exact hu.trans_eq (word_count _ _ _)

def Qg (b : Bool) := Layer.quota gWidth (gWidth/2) b
def Qb (b : Bool) := Layer.quota bWidth (bWidth/2) b

lemma fill_hits (h : (tree t).Walk b S U) (i : PairId t) :
    hits S (fillAt i) ≤ Qg b := by
  let l := base i + 2*span
  have h₀ := h.interval (fillAt i) l (by
    intro j
    change base i + (2*span+j.val) = base i + 2*span+j.val
    omega) (by
    intro j k hjk
    change stride * early i + (2*span+j.val) < stride * early i + (2*span+k.val)
    omega)
  exact h₀.trans_eq (G.counts (fillIn (U (l+gWidth)) i) b)

lemma tail_hits (h : (tree t).Walk b S U) (i : Fin t) :
    hits S (tailAt i) ≤ Qb b := by
  let l := stride * (21*t+i.val)
  have h₀ := h.interval (tailAt i) l (fun _ => rfl)
    (fun j k hjk => Nat.add_lt_add_left hjk (stride * last i))
  exact h₀.trans_eq (B.counts (tailIn (U (l+bWidth)) i) b)

end
end LowerHalf.Masks

-- Masks/Bill.lean

/-! The sum of both chain budgets for the three rounds. -/
namespace LowerHalf.Masks
open Finset
noncomputable section

variable {t : ℕ}

def H (i : PairId t) := size t - fstBit i
def W (i : PairId t) := size t - sndBit i
def T (i : Fin t) := size t - endBit i

lemma pos_le (i : PairId t) : pos i < 32*t := by unfold pos; split_ifs <;> omega

lemma twice (i : PairId t) : H i = 2*W i := by
  have hh := pos_le i
  unfold H W size fstBit sndBit early late bBits
  omega

def bill (t : ℕ) (b : Bool) :=
  (bound b + 2*Qg b)*(∑ i : PairId t, W i) + Qb b*(∑ i : Fin t, T i)

lemma split_cost (S : Finset (Cut t)) :
    ∑ d ∈ S, price d = (∑ i : PairId t,
      ((hits S (bodyAt i) + hits S (headAt i) * 2 + 2*hits S (fillAt i)) * W i)) +
      (∑ i : Fin t, hits S (tailAt i)*T i) := by
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    let _ : DecidablePred (fun d => d ∈ S) := fun d => Finset.decidableMem d S
    have hu : univ.filter (fun d => d ∈ S) = S := by ext x; simp
    have hu' := Finset.sum_filter (s := univ) (fun d => d ∈ S) price
    rw [hu] at hu'
    exact hu'
  rw [he,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  change (∑ i : PairId t, ∑ j : Fin span, if headAt i j ∈ S then H i else 0) +
      ((∑ i : PairId t, ∑ j : Fin gWidth, if fillAt i j ∈ S then H i else 0) +
      ((∑ i : PairId t, ∑ j : Fin span, if bodyAt i j ∈ S then W i else 0) +
      (∑ i : Fin t, ∑ j : Fin bWidth, if tailAt i j ∈ S then T i else 0))) = _
  simp only [sum_hits,twice]
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply congrArg (· + (∑ i : Fin t, hits S (tailAt i)*T i))
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  rw [split_cost,bill,mul_sum,mul_sum]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (pair_rise h i)
      (Nat.mul_le_mul_left 2 (fill_hits h i)))
  · exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (tail_hits h i))

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+size t)+bill t true+bill t false

lemma total_le (t : ℕ) : total t ≤ 2*(1+5*size t) +
    (span+2*gWidth)*(∑ i : PairId t, W i) + bWidth*(∑ i : Fin t, T i) := by
  have hp : bound true + bound false = span := rfl
  have hg : Qg true + Qg false = gWidth := Layer.quota_sum (Nat.div_le_self _ _)
  have hb : Qb true + Qb false = bWidth := Layer.quota_sum (Nat.div_le_self _ _)
  have hc := cut_card t
  calc
    _ ≤ 2*(1+5*size t)+bill t true+bill t false := by
      unfold total
      omega
    _ = _ := by
      rw [← hp, ← hg, ← hb]
      unfold bill
      ring

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(size t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Masks

-- Masks/Final.lean

/-! A bound strictly smaller than 0.479, including roundoff. -/
namespace LowerHalf.Masks
open Finset Filter
noncomputable section

lemma step_sum (n a h : ℕ) (ha : a ≤ n) :
    (∑ i : Fin n, if i.val < a then 0 else h) = (n-a)*h := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then 0 else h)]
  have he : ∀ b : ℕ, (∑ i ∈ range (a+b), if i < a then 0 else h) = b*h := by
    intro b
    rw [sum_range_add]
    have h₁ : ∑ i ∈ range a, (if i < a then 0 else h) = 0 := by
      exact sum_eq_zero (fun i hi => ite_eq_left (mem_range.mp hi))
    have h₂ : ∑ i ∈ range b, (if a+i < a then 0 else h) = b*h := by
      simp [Nat.not_lt.mpr (Nat.le_add_right a _)]
    rw [h₁,h₂,zero_add]
  simpa only [Nat.add_sub_of_le ha] using he (n-a)

lemma positions (t : ℕ) :
    2*(∑ i : PairId t, pos i) + 21*t = 525*t*t := by
  have he (i : PairId t) : pos i =
      i.val + (if i.val < 16*t then 0 else 8*t) + (if i.val < 20*t then 0 else 2*t) := by
    unfold pos; split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_add_distrib,
      step_sum (21*t) (16*t) (8*t) (by omega), step_sum (21*t) (20*t) (2*t) (by omega),
      show 21*t-16*t = 5*t by omega, show 21*t-20*t = t by omega]
  linarith only [Calendar.staircase (21*t)]

lemma sum_W (t : ℕ) : 2*(∑ i : PairId t, W i) = bBits*(819*t*t+21*t) := by
  have h (i : PairId t) : W i + bBits*pos i = 32*t*bBits := by
    have := pos_le i
    unfold W size sndBit late bBits
    omega
  have he : (∑ i : PairId t, W i) + bBits*(∑ i : PairId t, pos i) = 21*t*(32*t*bBits) := by
    rw [mul_sum,← sum_add_distrib,sum_congr rfl (fun i _ => h i),sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  have hp := congrArg (fun x => bBits*x) (positions t)
  linarith only [he,hp]

lemma sum_T (t : ℕ) : 2*(∑ i : Fin t, T i) = bBits*(t*t+t) := by
  have h (i : Fin t) : T i + bBits*i.val = t*bBits := by
    unfold T size endBit last bBits
    omega
  have he := Calendar.progression T bBits (t*bBits) h
  linarith only [he]

theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    10000 * total (t+1) ≤ 4789 * size t ^ 2 := by
  have h₁ := sum_W (t+1)
  have h₂ := sum_T (t+1)
  have h₃ := total_le (t+1)
  have h₄ := Nat.mul_le_mul_right t ht
  simp only [size, bBits, gBits, span, bWidth, gWidth] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄,ht]

theorem integer_upper {n : ℕ} (hn : size 1000000 ≤ Nat.log 2 n) :
    (f n)^10000 ≤ 2^(4789 * (Nat.log 2 n)^2) := by
  let t := Nat.log 2 n / size 1
  have ht : 1000000 ≤ t := by unfold size bBits at hn; unfold t size bBits; omega
  have hl : size t ≤ Nat.log 2 n := by unfold t size bBits; omega
  have hsize : Nat.log 2 n + 1 ≤ size (t+1) := by unfold t size bBits; omega
  have hu : n ≤ 2^(size (t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) hsize)
  obtain ⟨P,hP,hg,hh⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (hu.trans_eq hP.symm)
  exact combine ((Nat.sInf_le hz).trans (hz'.trans hh)) ((margin t ht).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (4789:ℝ)/10000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (size 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 10000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- If the coefficient exists, its binary value is at most 0.4789. -/
theorem coefficient {c : ℝ} (h : Tendsto ratio atTop (nhds c)) :
    c ≤ (4789:ℝ)/10000 := by
  by_contra! hgt
  have hg := (tendsto_order.mp h).1 _ hgt
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf.Masks

-- Four/Supply.lean

/-! Exact simultaneous counts for the lists and their expansions. -/
namespace LowerHalf.Four
open Finset
open LowerHalf.Masks (mix mix_spec bit_choices peak)

def ticket (q j : ℕ) :=
  (2*q*j+q).factorial / ((2*q*j).factorial*q.factorial)

theorem ticket_eq (q j : ℕ) :
    (2*q*j+q).choose (2*q*j) = ticket q j := by
  rw [Nat.choose_symm_add, Nat.add_choose]; rfl

def ways (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: s => ticket q j * ways q s

lemma ways_mix (q j : ℕ) (u : List Bool) (s : List ℕ)
    (hl : u.length = u.count true + s.length) :
    ways q (mix j u s) = ticket q j ^ u.count true * ways q s := by
  induction u generalizing s with
  | nil => have : s = [] := by simpa using hl.symm
           simp [this,mix,ways]
  | cons b u ih =>
    cases b
    · cases s with
      | nil =>
        have := List.count_le_length (a:=true) (l:=u)
        simp at hl; omega
      | cons x s =>
        have h := ih s (by simp at hl; omega)
        simp [mix,ways,h,mul_left_comm]
    · have h := ih s (by simp at hl; omega)
      simp [mix,ways,h,pow_succ,mul_assoc,mul_comm]

/-- n symbols in one copy, p total index, d distinct kinds,
m the product of the multiplicities to their own powers, b expansion choices. -/
def Supply (q j t n p d m b : ℕ) : Prop :=
  ∃ S : Finset (List ℕ), (n^n)^t ≤ ((2^28)^d * #S)*m^t ∧
    ∀ s ∈ S, s.length = n*t ∧ s.sum = p*t ∧ ways q s = b^t ∧ ∀ i ∈ s, j ≤ i

theorem single (q t j : ℕ) : Supply q j t 1 j 0 1 (ticket q j) := by
  have hw (k : ℕ) : ways q (List.replicate k j) = ticket q j ^ k := by
    induction k with
    | zero => simp [ways]
    | succ k ih => rw [List.replicate_succ,ways,ih,pow_succ']
  refine ⟨{List.replicate t j},by simp,?_⟩
  intro s hs
  rw [mem_singleton] at hs
  subst s
  simp [hw,Nat.mul_comm]

lemma join_bound {x n t d a b m : ℕ} (hn : 0 < n) (hsize : (x+n)*t+1 ≤ 2^28)
    (hb : b = (x*t+n*t).choose (x*t))
    (ha : (n^n)^t ≤ (2^28)^d*a*m^t) :
    ((x+n)^(x+n))^t ≤ (2^28)^(d+1)*(b*a)*(x^x*m)^t := by
  have hp := peak x n t hn
  rw [Nat.add_mul x n t,← hb,mul_pow] at hp
  rw [Nat.add_mul] at hsize
  calc
    _ ≤ _ := hp
    _ ≤ (2^28*b)*((x^x)^t*((2^28)^d*a*m^t)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hsize) (Nat.mul_le_mul_left _ ha)
    _ = _ := by rw [pow_succ (2^28:ℕ) d, mul_pow (x^x) m t]; ring

lemma step {q j t n p d m b : ℕ} (h : Supply q (j+1) t n p d m b) (x : ℕ)
    (hn : 0 < n) (hsize : (x+n)*t+1 ≤ 2^28) :
    Supply q j t (x+n) (j*x+p) (d+1) (x^x*m) (ticket q j^x*b) := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨U,hu,hU⟩ := bit_choices (x*t+n*t) (x*t)
  let f : List Bool × List ℕ → List ℕ := fun a => mix j a.1 a.2
  have aux (a) (ha : a ∈ U ×ˢ S) :
      (f a).length = (x+n)*t ∧ (f a).sum = (j*x+p)*t ∧ ways q (f a) = (ticket q j^x*b)^t ∧
      (∀ i ∈ f a, j ≤ i) ∧
      ((f a).map (fun i => i == j), (f a).filter (fun i => !(i == j))) = a := by
    rcases a with ⟨u,s⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    obtain ⟨hx,hy⟩ := hU _ h₁
    obtain ⟨hl,hh,hw,hm⟩ := hS _ h₂
    have H := mix_spec j u s (by rw [hx,hy,hl]) hm
    have G := ways_mix q j u s (by rw [hx,hy,hl])
    rw [hx,hy,hh] at H
    rw [hy,hw] at G
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc j,mul_pow,← pow_mul]
    exact ⟨H.1,H.2.1,G,H.2.2.2.1,Prod.ext H.2.2.2.2.1 H.2.2.2.2.2⟩
  have hinj : Set.InjOn f (↑(U ×ˢ S) : Set (List Bool × List ℕ)) := by
    intro x hx y hy he
    calc
      x = _ := (aux _ hx).2.2.2.2.symm
      _ = y := by rw [he]; exact (aux _ hy).2.2.2.2
  refine ⟨(U ×ˢ S).image f, ?_, ?_⟩
  · rw [card_image_of_injOn hinj,card_product]
    exact join_bound hn hsize hu hs
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := aux a ha
    exact ⟨h₁,h₂,h₃,h₄⟩

end LowerHalf.Four

-- Four/Capacity.lean

/-! A finite entropy certificate. Every numerical inequality is kernel checked. -/
namespace LowerHalf.Four
open Finset

def denom : ℕ :=
  326^326 * (284^284 * (174^174 * (99^99 *
  (54^54 * (28^28 * (15^15 * (7^7 * (4^4 * (2^2 * (1^1 * (1)))))))))))
def product (q : ℕ) :=
  ticket q 0^326 * (ticket q 1^284 * (ticket q 2^174 * (ticket q 3^99 *
  (ticket q 4^54 * (ticket q 5^28 * (ticket q 6^15 * (ticket q 7^7 *
  (ticket q 8^4 * (ticket q 9^2 * (ticket q 10^1 * (ticket q 11)))))))))))

set_option exponentiation.threshold 5000 in
theorem entropy : 2^4775 * denom^2 ≤ (995^995)^2 := by decide +kernel

theorem supply (q t : ℕ) (ht : t ≤ 206389) :
    Supply q 0 t 995 1495 11 denom (product q) := by
  have h11 := single q t 11
  have h10 := step (j:=10) h11 1 (by decide) (by omega)
  have h9 := step (j:=9) h10 2 (by decide) (by omega)
  have h8 := step (j:=8) h9 4 (by decide) (by omega)
  have h7 := step (j:=7) h8 7 (by decide) (by omega)
  have h6 := step (j:=6) h7 15 (by decide) (by omega)
  have h5 := step (j:=5) h6 28 (by decide) (by omega)
  have h4 := step (j:=4) h5 54 (by decide) (by omega)
  have h3 := step (j:=3) h4 99 (by decide) (by omega)
  have h2 := step (j:=2) h3 174 (by decide) (by omega)
  have h1 := step (j:=1) h2 284 (by decide) (by omega)
  have h0 := step (j:=0) h1 326 (by decide) (by omega)
  exact h0

theorem abundant {t c : ℕ} (ht : 2288 ≤ t)
    (h : (995^995)^t ≤ (2^28)^11*c*denom^t) : 2^(2387*t) ≤ c := by
  have hpos : 0 < denom := by decide +kernel
  have h₀ := Nat.pow_le_pow_left entropy t
  rw [mul_pow, ← pow_mul (2:ℕ) 4775 t, ← pow_mul denom 2 t, ← pow_mul (995^995:ℕ) 2 t] at h₀
  have h₁ := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow, ← pow_mul (995^995:ℕ) t 2, ← pow_mul denom t 2,
    ← pow_mul (2:ℕ) 28 11, ← pow_mul (2:ℕ) (28*11) 2, Nat.mul_comm t 2] at h₁
  have h₂ : 2^(4775*t) ≤ 2^(28*11*2)*c^2 :=
    Nat.le_of_mul_le_mul_right (h₀.trans h₁) (Nat.pow_pos hpos)
  have h₃ : (2^(2387*t))^2 ≤ c^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(28*11*2) by positivity)
    rw [← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28*11*2+2387*t*2 ≤ 4775*t)).trans h₂
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) h₃

inductive Scale
  | one | two | four | eight
  deriving DecidableEq

namespace Scale

instance : Fintype Scale := ⟨{one,two,four,eight},fun a => by cases a <;> decide⟩

def q : Scale → ℕ
  | one => 1 | two => 2 | four => 4 | eight => 8
def copies : Scale → ℕ
  | one => 206389 | two => 43673 | four => 9794 | eight => 2288
def rate : Scale → ℕ
  | one => 1516 | two => 3582 | four => 7987 | eight => 17099

set_option exponentiation.threshold 20000 in
set_option maxHeartbeats 600000 in
theorem capacity (s : Scale) : 2^s.rate ≤ product s.q := by
  cases s <;> decide +kernel

def early (s : Scale) := 2387*s.copies
def factor : Scale → ℕ
  | one => 8 | two => 4 | four => 2 | eight => 1
def late (s : Scale) := 39108608*s.factor
def span (s : Scale) := 5975*s.q*s.copies
def cost (s : Scale) := 2*s.q

theorem lists (s : Scale) :
    ∃ S : Finset (List ℕ), 2^s.early ≤ #S ∧
      ∀ a ∈ S, a.length = 995*s.copies ∧ a.sum = 1495*s.copies ∧
        2^s.late ≤ ways s.q a := by
  obtain ⟨S,hS,hs⟩ := supply s.q s.copies (by cases s <;> decide)
  refine ⟨S,abundant (by cases s <;> decide) hS,?_⟩
  intro a ha
  obtain ⟨hl,hp,hb,_⟩ := hs a ha
  refine ⟨hl,hp,?_⟩
  rw [hb]
  have h₁ := Nat.pow_le_pow_left s.capacity s.copies
  rw [← pow_mul] at h₁
  exact (Nat.pow_le_pow_right (by decide) (by cases s <;> decide)).trans h₁

end Scale
end LowerHalf.Four

-- Four/Words.lean

/-! A symbol j of scale q has 2qj ones, q free zeros and 2q terminal zeros. -/
namespace LowerHalf.Four
open Finset
noncomputable section

def front (q j : ℕ) := 2*q*j+q
def width (q j : ℕ) := front q j+2*q
def widthList (q : ℕ) (s : List ℕ) := 2*q*s.sum+3*q*s.length
def stem (q j : ℕ) := width q j-1

lemma grow {q i j : ℕ} (_hq : 0 < q) (h : i < j) : width q i ≤ front q j := by
  have hh := Nat.mul_le_mul_left (2*q) h
  rw [Nat.mul_succ] at hh
  unfold width front
  omega

lemma successor {q : ℕ} (hq : 0 < q) (j : ℕ) : stem q j+1 = width q j := by
  unfold stem width; omega

lemma stem_order {q i j : ℕ} (hq : 0 < q) (h : i < j) : stem q i < stem q j := by
  have hh := grow hq h
  unfold stem width; unfold width at hh; omega

def mask (q : ℕ) : List ℕ → List Bool
  | [] => []
  | j :: s => List.replicate (stem q j) true ++ false :: mask q s

lemma mask_inj {q : ℕ} (hq : 0 < q) : Function.Injective (mask q) := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons j t =>
      have := congrArg List.length h
      simp [mask] at this
  | cons i s ih =>
    intro t h
    cases t with
    | nil =>
      have := congrArg List.length h
      simp [mask] at this
    | cons j t =>
      simp only [mask] at h
      have hh := Masks.unary h
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd hh (stem_order hq hij).ne
      · subst j
        simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h
        exact congrArg _ (ih h)
      · exact absurd hh.symm (stem_order hq hij).ne

lemma width_cons (q j : ℕ) (s : List ℕ) :
    widthList q (j::s) = width q j + widthList q s := by
  simp only [widthList,width,front,List.sum_cons,List.length_cons]
  ring

lemma mask_length {q : ℕ} (hq : 0 < q) (s : List ℕ) :
    (mask q s).length = widthList q s := by
  induction s with
  | nil => simp [mask,widthList]
  | cons j s ih =>
    rw [mask,List.length_append,List.length_replicate,List.length_cons,ih,width_cons,← successor hq]
    omega

def cores (q j : ℕ) :=
  Classical.choose (Masks.bit_choices (2*q*j+q) (2*q*j))

lemma cores_card (q j : ℕ) : #(cores q j) = ticket q j :=
  (Classical.choose_spec (Masks.bit_choices (2*q*j+q) (2*q*j))).1.trans (ticket_eq _ _)

lemma both (s : List Bool) : s.count true + s.count false = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => cases x <;> simp <;> omega

lemma core_data {q j : ℕ} {u : List Bool} (h : u ∈ cores q j) :
    u.length = front q j ∧ u.count true = 2*q*j ∧ u.count false = q := by
  obtain ⟨hl,ht⟩ := (Classical.choose_spec (Masks.bit_choices (2*q*j+q) (2*q*j))).2 _ h
  exact ⟨hl,ht,by have := both u; omega⟩

def digit (q : ℕ) (u : List Bool) := u ++ List.replicate (2*q) false

def choices (q : ℕ) : List ℕ → Finset (List Bool)
  | [] => {[]}
  | j :: s => (cores q j ×ˢ choices q s).image (fun x => digit q x.1 ++ x.2)

lemma mem_choices {q j : ℕ} {s : List ℕ} {w : List Bool} :
    w ∈ choices q (j::s) ↔ ∃ z ∈ cores q j, ∃ v ∈ choices q s, digit q z ++ v = w := by
  simp only [choices,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨z,v,⟨hz,hv⟩,he⟩
    exact ⟨z,hz,v,hv,he⟩
  · rintro ⟨z,hz,v,hv,he⟩
    exact ⟨z,v,⟨hz,hv⟩,he⟩

lemma digit_data {j q : ℕ} {z : List Bool} (h : z ∈ cores q j) :
    (digit q z).length = width q j ∧ (digit q z).count true = 2*q*j ∧
    (digit q z).count false = 3*q := by
  obtain ⟨hl,ht,hf⟩ := core_data h
  simp [digit,hl,ht,hf,List.count_replicate,width]
  omega

lemma choices_card (q : ℕ) (s : List ℕ) : #(choices q s) = ways q s := by
  induction s with
  | nil => simp [choices,ways]
  | cons j s ih =>
    have hinj : Set.InjOn (fun x : List Bool × List Bool => digit q x.1 ++ x.2)
        (↑(cores q j ×ˢ choices q s) : Set (List Bool × List Bool)) := by
      rintro ⟨u,x⟩ hu ⟨v,y⟩ hv he
      have hu' : u ∈ cores q j := (mem_product.mp hu).1
      have hv' : v ∈ cores q j := (mem_product.mp hv).1
      change digit q u ++ x = digit q v ++ y at he
      simp only [digit,List.append_assoc] at he
      have ha := congrArg (List.take (front q j)) he
      rw [List.take_left' (core_data hu').1,List.take_left' (core_data hv').1] at ha
      subst v
      simp only [List.append_cancel_left_eq] at he
      exact Prod.ext rfl he
    rw [choices,card_image_of_injOn hinj,card_product,cores_card,ih,ways]

lemma choice_data {q : ℕ} {s : List ℕ} {w : List Bool} (h : w ∈ choices q s) :
    w.length = widthList q s ∧ w.count true = 2*q*s.sum ∧ w.count false = 3*q*s.length := by
  induction s generalizing w with
  | nil => simp [choices] at h; subst w; simp [widthList]
  | cons j s ih =>
    obtain ⟨z,hz,v,hv,rfl⟩ := mem_choices.mp h
    obtain ⟨a,b,c⟩ := digit_data hz
    obtain ⟨d,e,f⟩ := ih hv
    simp only [List.length_append,List.count_append,width_cons,List.sum_cons,
      List.length_cons,a,b,c,d,e,f]
    exact ⟨trivial,by ring,by ring⟩

end
end LowerHalf.Four

-- Four/Separation.lean

/-! Prefix separation at the first discrepancy of two masks. -/
namespace LowerHalf.Four

variable {q : ℕ}

lemma initial (q j : ℕ) (s : List ℕ) {i : ℕ} (h : i < stem q j) :
    (mask q (j::s))[i]? = some true := by
  rw [mask,List.getElem?_append_left (by simpa using h)]
  exact List.getElem?_replicate_of_lt h

lemma closing (q j : ℕ) (s : List ℕ) :
    (mask q (j::s))[stem q j]? = some false := by
  rw [mask,List.getElem?_append_right (by simp)]
  simp

lemma after (hq : 0 < q) (j : ℕ) (s : List ℕ) (i : ℕ) :
    (mask q (j::s))[width q j+i]? = (mask q s)[i]? := by
  rw [mask,← successor hq, List.getElem?_append_right (by simp; omega)]
  simp [Nat.add_assoc, Nat.add_comm 1 i]

lemma gap_end (hq : 0 < q) {j k : ℕ} (hjk : j < k) {z v : List Bool}
    (hz : z ∈ cores q j) (hv : v ∈ cores q k) (u w : List Bool) :
    ((digit q z ++ u).take (width q j)).count true + 2*q ≤
      ((digit q v ++ w).take (width q j)).count true := by
  have hj := digit_data hz
  have hk := core_data hv
  have hl : width q j ≤ v.length := (grow hq hjk).trans_eq hk.1.symm
  rw [List.take_left' hj.1, hj.2.1,digit,List.append_assoc,List.take_append_of_le_length hl]
  have h₁ := both (v.take (width q j))
  rw [List.length_take,min_eq_left hl] at h₁
  have h₂ := congrArg (List.count false) (List.take_append_drop (width q j) v)
  rw [List.count_append,hk.2.2] at h₂
  unfold width front at *
  omega

theorem mask_gap (hq : 0 < q) {s t : List ℕ} {u w : List Bool} (hu : u ∈ choices q s)
    (hw : w ∈ choices q t) {i : ℕ} (h₀ : (mask q s)[i]? = some false)
    (h₁ : (mask q t)[i]? = some true)
    (he : ∀ z < i, (mask q s)[z]? = (mask q t)[z]?) :
    (u.take (i+1)).count true + 2*q ≤ (w.take (i+1)).count true := by
  induction s generalizing t u w i with
  | nil => simp [mask] at h₀
  | cons j s ih =>
    cases t with
    | nil => simp [mask] at h₁
    | cons k t =>
      obtain ⟨z,hz,u',hu',rfl⟩ := mem_choices.mp hu
      obtain ⟨v,hv,w',hw',rfl⟩ := mem_choices.mp hw
      have hi : stem q j ≤ i := by
        by_contra! h
        rw [initial q j s h] at h₀
        contradiction
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have heq : i = stem q j := by
          by_contra h
          have hg := he (stem q j) (by omega)
          rw [closing,initial q k t (stem_order hq hjk)] at hg
          contradiction
        rw [heq,successor hq]
        exact gap_end hq hjk hz hv u' w'
      · subst k
        have hne : i ≠ stem q j := by
          rintro rfl
          rw [closing] at h₁
          contradiction
        let r := i - width q j
        have hi' : i = width q j+r := by have := successor hq j; unfold r; omega
        rw [hi',after hq] at h₀ h₁
        have htail : ∀ z < r, (mask q s)[z]? = (mask q t)[z]? := by
          intro z hh
          rw [← after hq j s,← after hq j t]
          exact he _ (by omega)
        have hind := ih hu' hw' h₀ h₁ htail
        have hx := digit_data hz
        have hy := digit_data hv
        have part {a : List Bool} (hs : a.length = width q j) (b : List Bool) :
            (a ++ b).take (i+1) = a ++ b.take (r+1) := by
          rw [show i+1 = a.length + (r+1) by omega,List.take_length_add_append]
        rw [part hx.1,part hy.1,List.count_append,List.count_append,hx.2.1,hy.2.1]
        omega
      · have hkj := stem_order hq hjk
        have hg := he (stem q k) (by omega)
        rw [initial q j s hkj,closing] at hg
        contradiction

end LowerHalf.Four

-- Four/Alphabet.lean

/-! Each block encodes two fixed-length messages. -/
namespace LowerHalf.Four.Scale
open LowerHalf.Masks (Str readAt read_ext read_some bool_total)
noncomputable section

structure Alphabet (s : Scale) where
  lists : Str s.early → List ℕ
  texts : Str s.early → Str s.late → List Bool
  li : Function.Injective lists
  ti : ∀ x, Function.Injective (texts x)
  len : ∀ x, (lists x).length = 995*s.copies
  index : ∀ x, (lists x).sum = 1495*s.copies
  ok : ∀ x y, texts x y ∈ choices s.q (lists x)

theorem alphabet_exists (s : Scale) : Nonempty (Alphabet s) := by
  obtain ⟨S,hS,hs⟩ := s.lists
  have hcard (a) : Fintype.card (Str a) = 2^a := by simp [Str]
  obtain ⟨j,hj⟩ := Function.Embedding.exists_of_card_le_finset
    ((hcard s.early).le.trans hS)
  have he (x : Str s.early) :
      ∃ k : Str s.late ↪ List Bool, Set.range k ⊆ ↑(choices s.q (j x)) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [hcard,choices_card]
    exact (hs _ (hj ⟨x,rfl⟩)).2.2
  choose k hk using he
  exact ⟨⟨j,fun x => k x,j.injective, fun x => (k x).injective,
    fun x => (hs _ (hj ⟨x,rfl⟩)).1, fun x => (hs _ (hj ⟨x,rfl⟩)).2.1,
    fun x y => hk x ⟨y,rfl⟩⟩⟩

variable (s : Scale)

def book := Classical.choice (alphabet_exists s)
def word (x : Str s.early) (y : Str s.late) := s.book.texts x y
def marks (x : Str s.early) := mask s.q (s.book.lists x)
def bound (b : Bool) :=
  if b then 2*s.q*(1495*s.copies) else 3*s.q*(995*s.copies)

theorem pos : 0 < s.q := by cases s <;> decide

theorem bound_sum : s.bound true + s.bound false = s.span := by
  simp [bound,span]; ring

lemma marks_len (x) : (s.marks x).length = s.span := by
  rw [marks,mask_length s.pos,widthList,s.book.len,s.book.index]
  exact s.bound_sum

lemma word_len (x y) : (s.word x y).length = s.span := by
  rw [word,(choice_data (s.book.ok x y)).1,widthList,s.book.len,s.book.index]
  exact s.bound_sum

lemma word_count (x y b) : (s.word x y).count b = s.bound b := by
  have h := choice_data (s.book.ok x y)
  cases b
  · rw [word,h.2.2,s.book.len]; rfl
  · rw [word,h.2.1,s.book.index]; rfl

lemma marks_ext {x x' : Str s.early}
    (h : ∀ i : Fin s.span, readAt (s.marks x) i = readAt (s.marks x') i) : x = x' :=
  s.book.li (mask_inj s.pos (read_ext (s.marks_len _) (s.marks_len _) h))

lemma word_ext {x : Str s.early} {y y' : Str s.late}
    (h : ∀ i : Fin s.span, readAt (s.word x y) i = readAt (s.word x y') i) : y = y' :=
  s.book.ti x (read_ext (s.word_len _ _) (s.word_len _ _) h)

lemma advance {x x' : Str s.early} {y y' : Str s.late} (b : Bool) (i : Fin s.span)
    (h₀ : readAt (s.marks x) i = !b) (h₁ : readAt (s.marks x') i = b)
    (hp : ∀ k : Fin s.span, k.val < i.val → readAt (s.marks x) k = readAt (s.marks x') k) :
    ((s.word x y).take (i.val+1)).count b + s.cost ≤
      ((s.word x' y').take (i.val+1)).count b := by
  have hm (x) : i.val < (s.marks x).length := by rw [marks_len]; exact i.isLt
  have he : ∀ z < i.val, (s.marks x)[z]? = (s.marks x')[z]? := by
    intro z hz
    rw [read_some (hz.trans (hm x)),read_some (hz.trans (hm x'))]
    exact congrArg some (hp ⟨z,hz.trans i.isLt⟩ hz)
  have ha := read_some (hm x)
  have hb := read_some (hm x')
  rw [h₀] at ha
  rw [h₁] at hb
  cases b
  · have hh := mask_gap s.pos (s.book.ok x' y') (s.book.ok x y) hb ha (fun _ hz => (he _ hz).symm)
    have h₃ := bool_total (s:=s.word x y) (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    have h₄ := bool_total (s:=s.word x' y') (i:=i.val+1) (by rw [word_len]; exact i.isLt)
    unfold word at h₃ h₄ ⊢
    unfold cost
    omega
  · exact mask_gap s.pos (s.book.ok x y) (s.book.ok x' y') ha hb he

end
end LowerHalf.Four.Scale

-- Four/Timing.lean

/-! Four rounds retaining (1 - 32⁻⁴) of the virtual information. -/
namespace LowerHalf.Four

abbrev Idx (t : ℕ) := Fin (33825*t)
def unit := 39108608
def size (t : ℕ) := unit*(1048575*t)
def virtual (t : ℕ) := unit*(1048576*t)

variable {t : ℕ}

/-- The remaining information in multiples of 16 units at an early decision. -/
def volume (i : Idx t) :=
  i.val + 1 + (if i.val < t then t else if i.val < 33*t then 31*t
                 else if i.val < 1057*t then 991*t else 31711*t)

lemma volume_le (i : Idx t) : volume i ≤ 65536*t := by
  unfold volume; split_ifs <;> omega

lemma volume_pos (i : Idx t) : 0 < volume i := by
  unfold volume; omega

def first (i : Idx t) := unit*(1048576*t-16*volume i)
def later (i : Idx t) (s : Scale) := unit*(1048576*t-s.factor*volume i)
def before : Scale → ℕ
  | .one => 0 | .two => 492650543 | .four => 596897994 | .eight => 620276272

lemma prior (i : Idx t) (s : Scale) : first i < later i s := by
  have hh := volume_le i
  have hl := volume_pos i
  cases s <;> simp only [first,later,Scale.factor,unit] <;> omega

def During (t l : ℕ) :=
  (∃ i : Idx t, l < 16*volume i ∧ 16*volume i ≤ l+16) ∨
    ∃ (i : Idx t) (s : Scale), l < s.factor*volume i ∧ s.factor*volume i ≤ l+s.factor

lemma round_cover {m l : ℕ} (hm : ∀ v, m < v → v ≤ 2*m → ∃ i : Idx t, volume i = v)
    (hl : m ≤ l) (hu : l < 32*m) : During t l := by
  by_cases a : l < 2*m
  · obtain ⟨i,hi⟩ := hm (l+1) (by omega) (by omega)
    exact .inr ⟨i,.eight,by simp [Scale.factor,hi]⟩
  by_cases b : l < 4*m
  · obtain ⟨i,hi⟩ := hm (l/2+1) (by omega) (by omega)
    exact .inr ⟨i,.four,by simp only [Scale.factor,hi]; omega⟩
  by_cases c : l < 8*m
  · obtain ⟨i,hi⟩ := hm (l/4+1) (by omega) (by omega)
    exact .inr ⟨i,.two,by simp only [Scale.factor,hi]; omega⟩
  by_cases d : l < 16*m
  · obtain ⟨i,hi⟩ := hm (l/8+1) (by omega) (by omega)
    exact .inr ⟨i,.one,by simp only [Scale.factor,hi]; omega⟩
  obtain ⟨i,hi⟩ := hm (l/16+1) (by omega) (by omega)
  exact .inl ⟨i,by rw [hi]; omega⟩

lemma cover (l : ℕ) (hl : t ≤ l) (hu : l < 1048576*t) : During t l := by
  by_cases h₁ : l < 32*t
  · apply round_cover _ hl h₁
    intro v hv h
    refine ⟨⟨v-t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  by_cases h₂ : l < 1024*t
  · apply round_cover (m:=32*t) _ (by omega) (by omega)
    intro v hv h
    refine ⟨⟨v-31*t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  by_cases h₃ : l < 32768*t
  · apply round_cover (m:=1024*t) _ (by omega) (by omega)
    intro v hv h
    refine ⟨⟨v-991*t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  apply round_cover (m:=32768*t) _ (by omega) (by omega)
  intro v hv h
  refine ⟨⟨v-31711*t-1,by omega⟩,?_⟩
  unfold volume; dsimp only; split_ifs <;> omega

lemma unpack (k a : ℕ) (h : a ≤ k ∧ k < a+16*unit) :
    ∃ (s : Scale) (z : Fin s.early), k = a+before s+z.val := by
  have aux (s : Scale) (hs : a+before s ≤ k ∧ k < a+before s+s.early) :
      ∃ (s : Scale) (z : Fin s.early), k = a+before s+z.val :=
    ⟨s,⟨k-(a+before s),by omega⟩,by dsimp only; omega⟩
  unfold unit at h
  by_cases h₁ : k < a+492650543
  · apply aux .one; simp only [before, Scale.early,Scale.copies]; omega
  by_cases h₂ : k < a+596897994
  · apply aux .two; simp only [before, Scale.early,Scale.copies]; omega
  by_cases h₃ : k < a+620276272
  · apply aux .four; simp only [before, Scale.early,Scale.copies]; omega
  apply aux .eight; simp only [before, Scale.early,Scale.copies]; omega

lemma locate (k : ℕ) (hk : k < size t) :
    (∃ (i : Idx t) (s : Scale) (j : Fin s.early), k = first i + before s + j.val) ∨
    (∃ (i : Idx t) (s : Scale) (j : Fin s.late), k = later i s + j.val) := by
  let l := 1048576*t-1-k/unit
  have hl : t ≤ l ∧ l < 1048576*t := by
    unfold size unit at hk; unfold l unit; omega
  unfold size unit at hk
  rcases cover _ hl.1 hl.2 with ⟨i,hu,hd⟩ | ⟨i,s,hu,hd⟩
  · left; refine ⟨i, unpack k (first i) ?_⟩
    unfold l unit at hu hd; unfold first unit; omega
  · right
    have hh : later i s ≤ k ∧ k < later i s + s.late := by
      unfold l unit at hu hd
      unfold later unit Scale.late
      cases s <;> simp only [Scale.factor] at hu hd ⊢ <;> omega
    exact ⟨i,s,⟨k-later i s,by omega⟩,by dsimp only; omega⟩

end LowerHalf.Four

-- Four/Order.lean

/-! The two orders on the same set of bit positions. -/
namespace LowerHalf.Four

abbrev Cut (t : ℕ) := Idx t × (Σ s : Scale, Fin s.span × Bool)
variable {t : ℕ}

def headAt (i : Idx t) (s : Scale) (j : Fin s.span) : Cut t := (i,⟨s,j,true⟩)
def bodyAt (i : Idx t) (s : Scale) (j : Fin s.span) : Cut t := (i,⟨s,j,false⟩)

def slot : Scale → ℕ
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3
def base (i : Idx t) (s : Scale) := 3000000000*(4*i.val+slot s)
def angle (d : Cut t) :=
  base d.1 d.2.1 + 2*d.2.2.1.val + (if d.2.2.2 then 1 else 0)
def off (d : Cut t) := if d.2.2.2 then first d.1 else later d.1 d.2.1
def price (d : Cut t) := virtual t - off d
def limit (t : ℕ) := 405900000000000*t
def clock (d : Cut t) := off d * limit t + angle d

lemma slot_lt (s : Scale) : slot s < 4 := by cases s <;> decide
lemma slot_eq {s s' : Scale} (h : slot s = slot s') : s = s' := by
  cases s <;> cases s' <;> simp [slot] at *
lemma span_lt (s : Scale) : s.span < 1500000000 := by cases s <;> decide

lemma angle_lt (d : Cut t) : angle d < limit t := by
  rcases d with ⟨i,s,j,b⟩
  have hj := j.isLt.trans (span_lt s)
  have hh := slot_lt s
  change base i s+2*j.val+(if b then 1 else 0) < limit t
  unfold base limit; split <;> omega

lemma angle_inj : Function.Injective (@angle t) := by
  rintro ⟨i,s,j,b⟩ ⟨k,s',l,c⟩ h
  change base i s+2*j.val+(if b then 1 else 0) =
    base k s'+2*l.val+(if c then 1 else 0) at h
  have hj := j.isLt.trans (span_lt s)
  have hl := l.isLt.trans (span_lt s')
  have hs := slot_lt s
  have ht := slot_lt s'
  unfold base at h
  have hi : i = k := Fin.ext (by split_ifs at h <;> omega)
  have he : s = s' := slot_eq (by split_ifs at h <;> omega)
  subst k s'
  have hu : j = l := Fin.ext (by split_ifs at h <;> omega)
  subst l
  have hb : b = c := by cases b <;> cases c <;> simp at h ⊢
  subst c
  rfl

lemma earlier {d e : Cut t} (h : off d < off e) : clock d < clock e := by
  unfold clock
  calc
    _ < off d*limit t+limit t := Nat.add_lt_add_left (angle_lt d) _
    _ = (off d+1)*limit t := (Nat.succ_mul _ _).symm
    _ ≤ off e*limit t := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

lemma clock_inj : Function.Injective (@clock t) := by
  intro d e h
  rcases lt_trichotomy (off d) (off e) with hh | hh | hh
  · exact absurd h (earlier hh).ne
  · unfold clock at h
    rw [hh] at h
    exact angle_inj (Nat.add_left_cancel h)
  · exact absurd h.symm (earlier hh).ne

lemma cut_card (t : ℕ) : Fintype.card (Cut t) ≤ limit t := by
  let f (d : Cut t) : Fin (limit t) := ⟨angle d,angle_lt d⟩
  have hf : Function.Injective f :=
    fun d e he => angle_inj (congrArg Fin.val he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

end LowerHalf.Four

-- Four/Messages.lean

/-! No freedom is left in the message prefix once the earlier bits are fixed. -/
namespace LowerHalf.Four
open LowerHalf.Masks (Str readAt)
noncomputable section

variable {t : ℕ}

def control (x : Str (size t)) (i : Idx t) (s : Scale) :=
  Calendar.part x (first i + before s) s.early
def dataIn (x : Str (size t)) (i : Idx t) (s : Scale) :=
  Calendar.part x (later i s) s.late
def tape (i : Idx t) (s : Scale) (x : Str (size t)) :=
  s.word (control x i s) (dataIn x i s)

def bit (x : Str (size t)) : Cut t → Bool
  | (i,⟨s,j,true⟩) => readAt (s.marks (control x i s)) j.val
  | (i,⟨s,j,false⟩) => readAt (tape i s x) j.val

lemma bit_head (x : Str (size t)) (i : Idx t) (s : Scale) (j : Fin s.span) :
    bit x (headAt i s j) = readAt (s.marks (control x i s)) j.val := rfl
lemma bit_body (x : Str (size t)) (i : Idx t) (s : Scale) (j : Fin s.span) :
    bit x (bodyAt i s j) = readAt (tape i s x) j.val := rfl

lemma from_before {u p j k a : ℕ} (hk : k < a) (hj : k = u+p+j) : u < a := by omega
lemma from_later {u j k a : ℕ} (hk : k < a) (hj : k = u+j) : u < a := by omega

def agrees (x y : Str (size t)) (a : ℕ) :=
  ∀ d : Cut t, off d < a → bit x d = bit y d

lemma same_header {x y : Str (size t)} {a : ℕ} (h : agrees x y a)
    (i : Idx t) (s : Scale) (ha : first i < a) : control x i s = control y i s := by
  apply s.marks_ext
  intro j
  have hh := h (headAt i s j) ha
  rw [bit_head,bit_head] at hh
  exact hh

lemma same_body {x y : Str (size t)} {a : ℕ} (h : agrees x y a)
    (i : Idx t) (s : Scale) (hl : later i s < a) : dataIn x i s = dataIn y i s := by
  apply s.word_ext (x:=control x i s)
  intro j
  have hh := h (bodyAt i s j) hl
  rw [bit_body,bit_body,tape,tape] at hh
  rw [← same_header h i s ((prior i s).trans hl)] at hh
  exact hh

lemma part_get {n p d : ℕ} {x y : Str n}
    (h : Calendar.part x p d = Calendar.part y p d) (j : Fin d) :
    Calendar.get x (p+j.val) = Calendar.get y (p+j.val) := congrFun h j

lemma recover {x y : Str (size t)} {a : ℕ}
    (h : ∀ d : Cut t, off d < a → bit x d = bit y d)
    (k : Fin (size t)) (hk : k.val < a) : x k = y k := by
  suffices hh : Calendar.get x k.val = Calendar.get y k.val by simpa [Calendar.get] using hh
  rcases locate k.val k.isLt with ⟨i,s,j,hj⟩ | ⟨i,s,j,hj⟩
  · rw [hj]
    exact part_get (p:=first i + before s) (d:=s.early)
      (same_header h i s (from_before hk hj)) j
  · rw [hj]
    exact part_get (p:=later i s) (d:=s.late)
      (same_body h i s (from_later hk hj)) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover (a:=size t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Str (size t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := Calendar.part y (off d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < off d
    · exact recover (a:=off d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - off d < price d := by
        have hle : size t ≤ virtual t := by unfold size virtual unit; omega
        unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [Calendar.part, Nat.add_sub_of_le (le_of_not_gt hk), Calendar.get] using hh

end
end LowerHalf.Four

-- Four/Potential.lean

/-! A charge of 2q for a header crossing and one for a text crossing. -/
namespace LowerHalf.Four
open Finset
open LowerHalf.Masks (Str readAt weight_next read_prefix)
noncomputable section

variable {t : ℕ} {S : Finset (Cut t)} {U : ℕ → Str (size t)} {b : Bool}

def level (i : Idx t) (s : Scale) (b : Bool) (x : Str (size t)) (k : ℕ) :=
  ((tape i s x).take k).count b

lemma tape_len (i : Idx t) (s : Scale) (x : Str (size t)) : (tape i s x).length = s.span :=
  s.word_len _ _

lemma missing (h : (tree t).Walk b S U) (d : Cut t) (hd : d ∉ S) :
    U (angle d) = U (angle d+1) := by
  apply h.rest
  intro e he heq
  have hh : e = d := (tree t).priority heq
  exact hd (hh ▸ he)

lemma at_body (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) (j : Fin s.span) :
    level i s b (U (base i s + 2*j.val)) j.val + (if bodyAt i s j ∈ S then 1 else 0) ≤
      level i s b (U (base i s + 2*j.val + 1)) (j.val+1) := by
  let x := U (base i s + 2*j.val)
  let y := U (base i s + 2*j.val + 1)
  have hy : j.val < (tape i s y).length := by rw [tape_len]; exact j.isLt
  have hx : j.val < (tape i s x).length := by rw [tape_len]; exact j.isLt
  change level i s b x j.val + _ ≤ level i s b y (j.val+1)
  unfold level
  rw [weight_next hy]
  split
  next hj =>
    have hc : (tree t).Cross b x y (bodyAt i s j) := h.hit hj
    have hh : readAt (tape i s y) j.val = b := hc.2.1
    have hp : (tape i s x).take j.val = (tape i s y).take j.val := by
      apply read_prefix hx.le hy.le
      intro k hk
      apply hc.2.2 (bodyAt i s ⟨k,hk.trans j.isLt⟩)
      change later i s * limit t + (base i s + 2*k) <
        later i s * limit t + (base i s + 2*j.val)
      omega
    rw [hh,hp,ite_eq_left (by rfl : b = b)]
  next hj =>
    have hxy : x = y := missing h _ hj
    rw [hxy]
    exact Nat.le_add_right _ _

lemma at_head (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) (j : Fin s.span) :
    level i s b (U (base i s + 2*j.val + 1)) (j.val+1) +
        (if headAt i s j ∈ S then s.cost else 0) ≤
      level i s b (U (base i s + 2*(j.val+1))) (j.val+1) := by
  rw [show base i s + 2*(j.val+1) = base i s + 2*j.val + 1 + 1 by omega]
  split
  next hj =>
    have hc := h.hit hj
    apply s.advance b j hc.1 hc.2.1
    intro k hk
    apply hc.2.2 (headAt i s k)
    change first i * limit t + (base i s + 2*k.val+1) <
      first i * limit t + (base i s + 2*j.val+1)
    omega
  next hj =>
    have hh : U (base i s + 2*j.val+1) = U (base i s + 2*j.val+1+1) := missing h _ hj
    rw [hh,Nat.add_zero]

lemma telescope {n : ℕ} (a : Fin n → ℕ) (g : ℕ → ℕ)
    (h : ∀ i : Fin n, g i.val + a i ≤ g (i.val+1)) :
    ∑ i, a i ≤ g n := by
  let v : ℕ → ℕ := fun i => if hi : i < n then a ⟨i,hi⟩ else 0
  have he : ∀ i : Fin n, a i = v i.val := by intro i; simp [v]
  rw [sum_congr rfl (fun i _ => he i), Fin.sum_univ_eq_sum_range v]
  have aux : ∀ m ≤ n, ∑ i ∈ range m, v i ≤ g m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h₀ := h ⟨m,hm⟩
      rw [show v m = a ⟨m,hm⟩ by simp [v,show m < n from hm]]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans h₀
  exact aux _ le_rfl

lemma sum_hits {n : ℕ} (S : Finset (Cut t)) (f : Fin n → Cut t) (p : ℕ) :
    ∑ j, (if f j ∈ S then p else 0) = hits S f * p := by
  let _ : DecidablePred (fun j => f j ∈ S) := fun j => Finset.decidableMem (f j) S
  refine (Finset.sum_filter (s := univ) (fun j => f j ∈ S) (fun _ => p)).symm.trans ?_
  rw [sum_const, smul_eq_mul]
  rfl

theorem pair_rise (h : (tree t).Walk b S U) (i : Idx t) (s : Scale) :
    hits S (bodyAt i s) + hits S (headAt i s) * s.cost ≤ s.bound b := by
  let g (k : ℕ) := level i s b (U (base i s + 2*k)) k
  let a (j : Fin s.span) :=
    (if bodyAt i s j ∈ S then 1 else 0) + (if headAt i s j ∈ S then s.cost else 0)
  have hs : ∀ j : Fin s.span, g j.val + a j ≤ g (j.val+1) := by
    intro j
    unfold g a
    have h₁ := at_body h i s j
    have h₂ := at_head h i s j
    omega
  have hu := telescope a g hs
  unfold g a level at hu
  rw [sum_add_distrib, sum_hits S (bodyAt i s) 1,sum_hits S (headAt i s) s.cost,
    Nat.mul_one, List.take_of_length_le (tape_len _ _ _).le] at hu
  exact hu.trans_eq (s.word_count _ _ _)

end
end LowerHalf.Four

-- Four/Bill.lean

/-! Summing the two bills. The reference length includes the discarded tail. -/
namespace LowerHalf.Four
open Finset
noncomputable section

variable {t : ℕ}

def W (i : Idx t) (s : Scale) := unit * (s.factor * volume i)

lemma head_price (i : Idx t) (s : Scale) (j : Fin s.span) :
    price (headAt i s j) = s.cost * W i s := by
  change virtual t - first i = _
  have hh := volume_le i
  cases s <;> simp only [first,virtual,unit,W,Scale.cost,Scale.q,Scale.factor] <;> omega

lemma body_price (i : Idx t) (s : Scale) (j : Fin s.span) :
    price (bodyAt i s j) = W i s := by
  change virtual t - later i s = _
  have hh := volume_le i
  cases s <;> simp only [later,virtual,unit,W,Scale.factor] <;> omega

def bill (t : ℕ) (b : Bool) :=
  ∑ i : Idx t, ∑ s : Scale, s.bound b * W i s

lemma block_cost (S : Finset (Cut t)) (i : Idx t) (s : Scale) :
    (∑ j : Fin s.span, ((if headAt i s j ∈ S then price (headAt i s j) else 0) +
       (if bodyAt i s j ∈ S then price (bodyAt i s j) else 0))) =
      (hits S (bodyAt i s) + hits S (headAt i s) * s.cost) * W i s := by
  simp only [head_price,body_price,sum_add_distrib,sum_hits]
  ring

theorem budget (t : ℕ) (b : Bool) : (tree t).Budget b price (bill t b) := by
  intro S U h
  have he : ∑ d ∈ S, price d = ∑ d : Cut t, if d ∈ S then price d else 0 := by
    let _ : DecidablePred (fun d => d ∈ S) := fun d => Finset.decidableMem d S
    have hu : univ.filter (fun d => d ∈ S) = S := by ext x; simp
    have hu' := Finset.sum_filter (s := univ) (fun d => d ∈ S) price
    rw [hu] at hu'
    exact hu'
  rw [he,bill,Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro s _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  exact (block_cost S i s).le.trans (Nat.mul_le_mul_right _ (pair_rise h i s))

def factorSum := 5975*8*262144*unit

lemma scales (i : Idx t) :
    (∑ s : Scale, s.bound true * W i s) + (∑ s : Scale, s.bound false * W i s) =
      factorSum * volume i := by
  rw [← sum_add_distrib]
  simp only [← Nat.add_mul,Scale.bound_sum]
  have hall : (univ : Finset Scale) = {.one,.two,.four,.eight} := rfl
  rw [hall]
  simp [W,Scale.factor,Scale.span,Scale.q,Scale.copies,factorSum]
  ring

lemma both_bills (t : ℕ) :
    bill t true + bill t false = factorSum * ∑ i : Idx t, volume i := by
  unfold bill
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl (fun i _ => scales i)

def total (t : ℕ) := 2*(1+Fintype.card (Cut t)+size t)+bill t true+bill t false

lemma total_le (t : ℕ) :
    total t ≤ 2*(1+limit t+size t) + factorSum * (∑ i : Idx t, volume i) := by
  rw [total,Nat.add_assoc _ (bill t true),both_bills]
  have := cut_card t
  omega

theorem example_set (t : ℕ) : ∃ P : Finset Point, #P = 2^(size t) ∧ General (P : Set Point) ∧
    #(polygons P) ≤ 2^(total t) :=
  (messages t).planar (budget t) (bits_card _)

end
end LowerHalf.Four

-- Four/Final.lean

/-! The sum of the four rounds and the 0.4698 estimate. -/
namespace LowerHalf.Four
open Finset Filter
noncomputable section

lemma step_sum (n a h : ℕ) (ha : a ≤ n) :
    (∑ i : Fin n, if i.val < a then 0 else h) = (n-a)*h := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then 0 else h)]
  have he : ∀ b : ℕ, (∑ i ∈ range (a+b), if i < a then 0 else h) = b*h := by
    intro b
    rw [sum_range_add]
    have h₁ : ∑ i ∈ range a, (if i < a then 0 else h) = 0 := by
      exact sum_eq_zero (fun i hi => ite_eq_left (mem_range.mp hi))
    have h₂ : ∑ i ∈ range b, (if a+i < a then 0 else h) = b*h := by
      simp [Nat.not_lt.mpr (Nat.le_add_right a _)]
    rw [h₁,h₂,zero_add]
  simpa only [Nat.add_sub_of_le ha] using he (n-a)

lemma volume_sum (t : ℕ) :
    2*(∑ i : Idx t, volume i) = 3224374275*t*t+33825*t := by
  have he (i : Idx t) : volume i =
      i.val + (1+t) + (if i.val < t then 0 else 30*t) +
      (if i.val < 33*t then 0 else 960*t) + (if i.val < 1057*t then 0 else 30720*t) := by
    unfold volume; split_ifs <;> omega
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,
      step_sum (33825*t) t (30*t) (by omega),
      step_sum (33825*t) (33*t) (960*t) (by omega),
      step_sum (33825*t) (1057*t) (30720*t) (by omega),
      show 33825*t-t = 33824*t by omega, show 33825*t-33*t = 33792*t by omega,
      show 33825*t-1057*t = 32768*t by omega, sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  linarith only [Calendar.staircase (33825*t)]

theorem margin (t : ℕ) (ht : 1000000 ≤ t) :
    5000 * total (t+1) ≤ 2349 * size t ^ 2 := by
  have h₁ := volume_sum (t+1)
  have h₂ := total_le (t+1)
  have h₃ := Nat.mul_le_mul_right t ht
  simp only [size, factorSum, limit, unit] at h₂ ⊢
  linarith only [h₁,h₂,h₃,ht]

theorem integer_upper {n : ℕ} (hn : size 1000000 ≤ Nat.log 2 n) :
    (f n)^5000 ≤ 2^(2349 * (Nat.log 2 n)^2) := by
  let t := Nat.log 2 n / size 1
  have ht : 1000000 ≤ t := by unfold size unit at hn; unfold t size unit; omega
  have hl : size t ≤ Nat.log 2 n := by unfold t size unit; omega
  have hsize : Nat.log 2 n + 1 ≤ size (t+1) := by unfold t size unit; omega
  have hu : n ≤ 2^(size (t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) hsize)
  obtain ⟨P,hP,hg,hh⟩ := example_set (t+1)
  obtain ⟨z,hz,hz'⟩ := count_subset P hg (hu.trans_eq hP.symm)
  exact combine ((Nat.sInf_le hz).trans (hz'.trans hh)) ((margin t ht).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)))

theorem upper : ∀ᶠ n in atTop, ratio n ≤ (2349:ℝ)/5000 := by
  have hlog (K : ℕ) : ∀ᶠ n in atTop, K ≤ Nat.log 2 n := by
    exact eventually_atTop.2 ⟨2^K,fun _ hn => Nat.le_log_of_pow_le (by decide) hn⟩
  have htwo : ∀ᶠ n : ℕ in atTop, 1 < n := eventually_atTop.2 ⟨2,fun _ hn => hn⟩
  apply ((hlog (size 1000000)).and htwo).mono
  intro n hn
  have h := log_integer hn.2 (f_pos n) (by decide : 0 < 5000) (integer_upper hn.1)
  simpa only [ratio, Nat.cast_ofNat] using h

/-- If the coefficient exists, its binary value is at most 0.4698. -/
theorem coefficient {c : ℝ} (h : Tendsto ratio atTop (nhds c)) :
    c ≤ (2349:ℝ)/5000 := by
  by_contra! hgt
  have hg := (tendsto_order.mp h).1 _ hgt
  obtain ⟨n,hl,hr⟩ := (upper.and hg).exists
  exact hr.not_ge hl

end
end LowerHalf.Four

-- LowerHalf.lean

/-! Erdős–Hammer 838. A strict upper bound on the leading coefficient. -/

#print LowerHalf.NoThree
#print LowerHalf.Extreme
#print LowerHalf.polygons
#print LowerHalf.counts
#print LowerHalf.f
#print LowerHalf.ratio
#check LowerHalf.minimum_attained
#check LowerHalf.integer_upper
#check LowerHalf.upper
#check LowerHalf.not_half
#print axioms LowerHalf.minimum_attained
#print axioms LowerHalf.integer_upper
#print axioms LowerHalf.upper
#print axioms LowerHalf.not_half

-- Masks.lean

/-! Erdős–Hammer 838. A finite mask code gives a coefficient at most 4789/10000. -/

#print LowerHalf.NoThree
#print LowerHalf.Extreme
#print LowerHalf.polygons
#print LowerHalf.counts
#print LowerHalf.f
#print LowerHalf.ratio
#check LowerHalf.minimum_attained
#check LowerHalf.Masks.integer_upper
#check LowerHalf.Masks.upper
#check LowerHalf.Masks.coefficient
#print axioms LowerHalf.Masks.integer_upper
#print axioms LowerHalf.Masks.upper
#print axioms LowerHalf.Masks.coefficient

-- Four.lean

/-! Erdős–Hammer 838. The four-scale construction gives a coefficient at most 2349/5000. -/

#print LowerHalf.NoThree
#print LowerHalf.Extreme
#print LowerHalf.polygons
#print LowerHalf.counts
#print LowerHalf.f
#print LowerHalf.ratio
#check LowerHalf.minimum_attained
#check LowerHalf.Four.integer_upper
#check LowerHalf.Four.upper
#check LowerHalf.Four.coefficient
#print axioms LowerHalf.Four.integer_upper
#print axioms LowerHalf.Four.upper
#print axioms LowerHalf.Four.coefficient
