import Masks.Binomial
import Mathlib.Data.Finset.Prod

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
