module
public import Strips.Debit

@[expose] public section
/-! Greedy simultaneous tests on two finite families of tuples. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {α β κ ι : Type*}

theorem count_half {X : Finset α} {Y : Finset β} (hx : X.Nonempty) (hy : Y.Nonempty)
    {R : α → β → Prop} {S : β → α → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ Y, R x y → ¬ S y x) :
    (∃ x ∈ X, 2 * (Y.filter (R x)).card ≤ Y.card) ∨
    (∃ y ∈ Y, 2 * (X.filter (S y)).card ≤ X.card) := by
  by_contra! hfail
  have h1 := sum_lt_sum_of_nonempty hx hfail.1
  have h2 := sum_lt_sum_of_nonempty hy hfail.2
  have hsum : ∑ x ∈ X, (Y.filter (R x)).card + ∑ y ∈ Y, (X.filter (S y)).card ≤
      X.card * Y.card := by
    have e1 : ∀ x, (Y.filter (R x)).card = ∑ y ∈ Y, (if R x y then 1 else 0 : ℕ) :=
      fun x ↦ by simp
    have e2 : ∀ y, (X.filter (S y)).card = ∑ x ∈ X, (if S y x then 1 else 0 : ℕ) :=
      fun y ↦ by simp
    simp only [e1,e2]
    rw [sum_comm (s:=Y),← sum_add_distrib]
    apply le_trans _ (show (∑ _x ∈ X, ∑ _y ∈ Y, (1:ℕ)) ≤ X.card*Y.card from by simp)
    refine sum_le_sum fun x hx ↦ ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy ↦ ?_
    by_cases hr : R x y
    · simp [hr,h x hx y hy hr]
    · simp only [ite_eq_right hr, zero_add]
      split <;> simp
  simp only [sum_const,smul_eq_mul,← mul_sum] at h1 h2
  rw [Nat.mul_comm Y.card X.card] at h2
  omega

variable {f : κ → ι → Bool} {T : α → Finset ι} {G : α → Finset κ}
    {X Y : Finset α} {k d : ℕ}

/-- One step reduces the product of the residual family sizes by a factor two. -/
theorem cover_pairs (hG : ∀ a, (G a).card ≤ k) (hsize : X.card * Y.card < 2^d)
    (h : ∀ x ∈ X, ∀ y ∈ Y, Flat f (G x) (T y) → ¬ Flat f (G y) (T x)) :
    ∃ C : Finset κ, C.card ≤ d*k ∧
      ∀ x ∈ X, ∀ y ∈ Y, Flat f C (T x) → ¬ Flat f C (T y) := by
  induction d generalizing X Y with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro x hx y hy
    exact False.elim (hsize.not_ge (Nat.mul_pos (card_pos.mpr ⟨_,hx⟩) (card_pos.mpr ⟨_,hy⟩)))
  | succ d ih =>
    rcases X.eq_empty_or_nonempty with rfl|hx
    · exact ⟨∅,by simp,by simp⟩
    rcases Y.eq_empty_or_nonempty with rfl|hy
    · exact ⟨∅,by simp,by simp⟩
    rw [pow_succ] at hsize
    rcases count_half hx hy (R:=fun x y ↦ Flat f (G x) (T y))
      (S:=fun y x ↦ Flat f (G y) (T x)) h with ⟨x,hx',hj⟩|⟨y,hy',hj⟩
    · let Z := Y.filter (fun y ↦ Flat f (G x) (T y))
      have hc : X.card * Z.card < 2^d := by
        have hle : X.card * Z.card * 2 ≤ X.card * Y.card := by
          rw [Nat.mul_assoc,Nat.mul_comm Z.card]
          exact Nat.mul_le_mul_left _ hj
        omega
      obtain ⟨C,hC,hh⟩ := ih hc (fun i hi j hj ↦ h i hi j (mem_filter.mp hj).1)
      refine ⟨C ∪ G x,(card_union_le _ _).trans ?_,?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hC (hG _)
      intro i hi j hj h1 h2
      exact hh i hi j (mem_filter.mpr ⟨hj,h2.mono subset_union_right (Subset.refl _)⟩)
        (h1.mono subset_union_left (Subset.refl _)) (h2.mono subset_union_left (Subset.refl _))
    · let Z := X.filter (fun x ↦ Flat f (G y) (T x))
      have hc : Z.card * Y.card < 2^d := by
        have hle : Z.card * Y.card * 2 ≤ X.card * Y.card := by
          rw [Nat.mul_comm _ 2, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ hj
        omega
      obtain ⟨C,hC,hh⟩ := ih hc (fun i hi j hj ↦ h i (mem_filter.mp hi).1 j hj)
      refine ⟨C ∪ G y,(card_union_le _ _).trans ?_,?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hC (hG _)
      intro i hi j hj h1 h2
      exact hh i (mem_filter.mpr ⟨hi,h1.mono subset_union_right (Subset.refl _)⟩) j hj
        (h1.mono subset_union_left (Subset.refl _)) (h2.mono subset_union_left (Subset.refl _))

/-- Replacing a surviving pair by a mutually homogeneous pair can be done
without changing either of its two labels. -/
theorem refine_pairs [Fintype β] (L : α → β)
    (hG : ∀ a, (G a).card ≤ k) (hsize : X.card * Y.card < 2^d) (f : κ → ι → Bool)
    (T : α → Finset ι) :
    ∃ C : Finset κ, C.card ≤ Fintype.card β * Fintype.card β * (d*k) ∧
      ∀ x ∈ X, ∀ y ∈ Y, Flat f C (T x) → Flat f C (T y) →
        ∃ a ∈ X, ∃ b ∈ Y, L a = L x ∧ L b = L y ∧
          Flat f (G a) (T b) ∧ Flat f (G b) (T a) := by
  have hex : ∀ l : β × β, ∃ C : Finset κ, C.card ≤ d*k ∧
      ∀ x ∈ X, ∀ y ∈ Y, L x = l.1 → L y = l.2 → Flat f C (T x) → Flat f C (T y) →
        ∃ a ∈ X, ∃ b ∈ Y, L a = l.1 ∧ L b = l.2 ∧ Flat f (G a) (T b) ∧ Flat f (G b) (T a) := by
    intro l
    by_cases h : ∃ a ∈ X, ∃ b ∈ Y, L a = l.1 ∧ L b = l.2 ∧
        Flat f (G a) (T b) ∧ Flat f (G b) (T a)
    · exact ⟨∅,by simp,fun _ _ _ _ _ _ _ _ ↦ h⟩
    let A := X.filter (fun x ↦ L x = l.1)
    let B := Y.filter (fun y ↦ L y = l.2)
    have hAB : A.card * B.card < 2^d := lt_of_le_of_lt (Nat.mul_le_mul (card_filter_le _ _)
      (card_filter_le _ _)) hsize
    have hcut : ∀ x ∈ A, ∀ y ∈ B, Flat f (G x) (T y) → ¬ Flat f (G y) (T x) := by
      intro x hx y hy h1 h2
      obtain ⟨hxa,hxl⟩ := mem_filter.mp hx
      obtain ⟨hyb,hyl⟩ := mem_filter.mp hy
      exact h ⟨x,hxa,y,hyb,hxl,hyl,h1,h2⟩
    obtain ⟨C,hC,hc⟩ := cover_pairs hG hAB hcut
    exact ⟨C,hC,fun x hx y hy ex ey px py ↦
      False.elim (hc x (mem_filter.mpr ⟨hx,ex⟩) y (mem_filter.mpr ⟨hy,ey⟩) px py)⟩
  choose C hC hc using hex
  refine ⟨univ.biUnion C,card_biUnion_le.trans ?_,?_⟩
  · simpa only [smul_eq_mul,card_univ,Fintype.card_prod] using
      sum_le_card_nsmul univ (fun l ↦ (C l).card) (d*k) (fun l _ ↦ hC l)
  intro x hx y hy fx fy
  have hsub : C (L x,L y) ⊆ univ.biUnion C :=
    fun z hz ↦ mem_biUnion.mpr ⟨_,mem_univ _,hz⟩
  exact hc (L x,L y) x hx y hy rfl rfl (fx.mono hsub (Subset.refl _))
    (fy.mono hsub (Subset.refl _))

end Mesh838.Corridor
