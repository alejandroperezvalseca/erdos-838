module
public import Grids.Nets

@[expose] public section
/-! Scale recursion. Only finitely many projections are needed. -/
noncomputable section
namespace Mesh838
open Real Finset
open scoped Classical

variable {ι : Type*}

def observe (D : ι → Test) (A B : ℝ) (net : Test) (i : ι) : Test :=
  fun x y ↦ 0 ≤ x ∧ x ≤ A ∧ 0 ≤ y ∧ y ≤ B ∧ net x y ∧ D i x y

theorem observe_iff {D : ι → Test} {A B : ℝ} {net : Test} {i j : ι} :
    observe D A B net i = observe D A B net j ↔
      ∀ x y, 0 ≤ x → x ≤ A → 0 ≤ y → y ≤ B → net x y → (D i x y ↔ D j x y) := by
  constructor
  · intro h x y hx hx' hy hy' hn
    have e := congrFun (congrFun h x) y
    simpa [observe, hx, hx', hy, hy', hn] using e
  · intro h
    funext x y
    apply propext
    constructor
    · rintro ⟨hl, hr, hb, ht, hn, hd⟩
      exact ⟨hl, hr, hb, ht, hn, (h x y hl hr hb ht hn).mp hd⟩
    · rintro ⟨hl, hr, hb, ht, hn, hd⟩
      exact ⟨hl, hr, hb, ht, hn, (h x y hl hr hb ht hn).mpr hd⟩

theorem observe_sq {D : ι → Test} {A B a : ℝ} (ha : 0 < a) (u v : ℝ) :
    observe D A B (Sq a u v) = grid D A B a u v := by
  funext i x y
  simp only [observe, Sq, grid, traceAt, mem_axis ha]
  exact propext (by constructor
                    · rintro ⟨hl, hr, hb, ht, ⟨hx,hy⟩, hd⟩
                      exact ⟨⟨hl,hr,hx⟩, ⟨hb,ht,hy⟩, hd⟩
                    · rintro ⟨⟨hl,hr,hx⟩, ⟨hb,ht,hy⟩, hd⟩
                      exact ⟨hl, hr, hb, ht, ⟨hx,hy⟩, hd⟩)

def Separated (s : Finset ι) (d : ι → ι → ℝ) (D : ι → Test) (A B : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ z t : ℝ, 0 ≤ z ∧ z + d i j ≤ A ∧
    0 ≤ t ∧ t + d i j ≤ B ∧
    ∀ x y, z < x → x < z + d i j → t < y → y < t + d i j →
        ¬ (D i x y ↔ D j x y)

section
variable {s : Finset ι} {d : ι → ι → ℝ} {D : ι → Test}
  {A B a p w : ℝ} (hs : Separated s d D A B) (hb : Budget s d p w)

include hs in
theorem decodes {h : ℝ} {net : Test} (hc : Covers net h) :
    Decodes s d h (observe D A B net) := by
  intro i hi j hj hne he
  by_contra! h
  obtain ⟨z,t,hz,hz',ht,ht',he'⟩ := hs i hi j hj hne
  obtain ⟨x,y,hx,hx',hy,hy',hn⟩ := hc z t
  exact he' x y hx (by linarith) hy (by linarith)
    (observe_iff.mp he x y (by linarith) (by linarith) (by linarith) (by linarith) hn)

include hs hb in
theorem step_one (ha : 0 < a) (u v : ℝ) :
    score s (observe D A B (Sq a u v)) +
      score s (observe D A B (Sq a (u+a/3) (v+a/3))) +
      score s (observe D A B (Sq a (u+2*a/3) (v+2*a/3))) ≤
      score s (observe D A B (Trio a u v)) + 2 * (s.card:ℝ)*(p*a+w) := by
  apply merge3 hb ha (decodes hs (covers_sq ha _ _))
    (decodes hs (covers_sq ha _ _)) (decodes hs (covers_sq ha _ _))
  intro i j h0 h1 h2
  apply observe_iff.mpr
  intro x y l r b t hn
  rcases hn with h | h | h
  · exact observe_iff.mp h0 x y l r b t h
  · exact observe_iff.mp h1 x y l r b t h
  · exact observe_iff.mp h2 x y l r b t h

include hs hb in
theorem step_two (ha : 0 < a) (u v : ℝ) :
    score s (observe D A B (Trio a u v)) +
      score s (observe D A B (Trio a (u+a/2) v)) ≤
      score s (observe D A B (Duo a u v)) + (s.card:ℝ)*(p*(2*a/3)+w) := by
  apply merge hb (by positivity) (decodes hs (covers_trio ha _ _))
    (decodes hs (covers_trio ha _ _))
  intro i j h0 h1
  apply observe_iff.mpr
  intro x y l r b t hn
  rcases hn with h | h
  · exact observe_iff.mp h0 x y l r b t h
  · exact observe_iff.mp h1 x y l r b t h

include hs hb in
theorem step_three (ha : 0 < a) (u v : ℝ) :
    score s (observe D A B (Duo a u v)) +
      score s (observe D A B (Duo a u (v+a/2))) ≤
      score s (observe D A B (Trio (a/2) u v)) + (s.card:ℝ)*(p*(a/2)+w) := by
  apply merge hb (by positivity) (decodes hs (covers_duo ha _ _))
    (decodes hs (covers_duo ha _ _))
  intro i j h0 h1
  apply observe_iff.mpr
  intro x y l r b t hn
  rcases half_trio hn with h | h
  · exact observe_iff.mp h0 x y l r b t h
  · exact observe_iff.mp h1 x y l r b t h

include hs hb in
theorem some_trio (ha : 0 < a) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ d i j) :
    ∃ u v, score s (observe D A B (Trio a u v)) ≤
      (s.card:ℝ) * (w + 11/21*p*a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hn
    refine ⟨0, 0, ?_⟩
    rw [score_eq_zero (decodes hs (covers_trio ha 0 0)) (fun i hi j hj hne ↦ ?_)]
    · positivity
    · linarith [hd i hi j hj hne]
  | succ n ih =>
    rw [pow_succ] at hn
    obtain ⟨u,v,h⟩ := ih (a:=a/2) (by positivity) (by linarith)
    by_contra! hf
    linarith only [step_two hs hb ha u v, step_two hs hb ha u (v+a/2),
      step_three hs hb ha u v, h, hf u v, hf (u+a/2) v, hf u (v+a/2), hf (u+a/2) (v+a/2)]

include hs hb in
theorem entropy_grid (hD : ∀ i, Lower (D i)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hp : 0 ≤ p) (hw : 0 ≤ w)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ d i j)
    {b : ℝ} (hn : (2:ℝ)^b ≤ (s.card:ℝ)) :
    b - 4 - w - 53/63 * p * a ≤ (A+B)/a := by
  have hn' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) b) hn
  have hne := card_pos.mp (Nat.cast_pos.mp hn')
  have low : ∀ u v, (s.card:ℝ) * (b-((A+B)/a+4)) ≤
      score s (observe D A B (Sq a u v)) := by
    intro u v
    rw [observe_sq ha]
    exact score_lower hne _ hn (grid_bound hD hA hB ha u v)
  obtain ⟨u,v,hh⟩ := some_trio hs hb ha hp hw hδ hd
  apply le_of_mul_le_mul_left _ hn'
  linarith only [step_one hs hb ha u v, low u v, low (u+a/3) (v+a/3),
    low (u+2*a/3) (v+2*a/3), hh]

end
end Mesh838
