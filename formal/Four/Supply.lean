import Masks.Stock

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
