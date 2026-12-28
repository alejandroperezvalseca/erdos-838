import LowerHalf.Tree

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
