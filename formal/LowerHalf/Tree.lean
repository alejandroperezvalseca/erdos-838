import LowerHalf.Geometry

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
