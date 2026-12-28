module
public import Strips.Profiles
public import Strips.Board

@[expose] public section
/-! A common separating square from discrete contacts at the two ends of each edge. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

variable {ι J κ : Type*}

abbrev Palette (b : ℕ) := Fin (b+1) → Fin (b+1) → Bool

namespace Board
variable (D : Board ι J) {s b : ℕ} {r : J} {U V A B : Finset ι}

def label (b : ℕ) (r : J) (i : ι) : Palette b :=
  fun x y ↦ decide (D.panel r i x.val y.val)

theorem label_eq {x y : ℕ} {p q : ι}
    (h : D.label b r p = D.label b r q) (hx : x ≤ b) (hy : y ≤ b) :
    D.panel r p x y ↔ D.panel r q x y := by
  have he := congrFun (congrFun h ⟨x,by omega⟩) ⟨y,by omega⟩
  simpa only [label,decide_eq_decide] using he

theorem transfer_square (hs : 0 < s) (ha : D.A r ≤ b) (hb : D.B r ≤ b)
    (hu : Copy (D.label b r) A U) (hv : Copy (D.label b r) B V)
    (h : D.Square s r U V) : D.Square s r A B := by
  obtain ⟨a,c,h1,h2,hU,hV⟩ := h
  refine ⟨a,c,h1,h2,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,he⟩ := hu p hp
    exact mt (D.label_eq (x:=a+1) (y:=c+1) he (by omega) (by omega)).mp (hU _ hq)
  · intro p hp
    obtain ⟨q,hq,he⟩ := hv p hp
    exact (D.label_eq he (h1.trans ha) (h2.trans hb)).mpr (hV _ hq)

end Board

structure Contact {D : Board ι J} (r : J) (X : ι → ℝ) (s : ℕ)
    (f : κ → ι → Bool) (G : ι → Finset κ) (U V : Finset ι) where
  x : ι → ι → ℕ
  y : ι → ι → ℕ
  cut : ∀ i j k, i ≠ j → i ≠ k → (∀ c ∈ G i, f c j = f c k) →
    (X i < X j ↔ X i < X k) ∧ x i j = x i k ∧ y i j = y i k
  cross : ∀ i j, (i ∈ U ∧ j ∈ V) ∨ (i ∈ V ∧ j ∈ U) → X i < X j →
    x i j + s ≤ x j i ∧ y i j + s ≤ y j i ∧
    x j i ≤ D.A r ∧ y j i ≤ D.B r ∧
    ¬ D.panel r i (x i j+1) (y i j+1) ∧ D.panel r j (x j i) (y j i)

variable {D : Board ι J} {r : J} {X : ι → ℝ} {s : ℕ}
    {f : κ → ι → Bool} {G : ι → Finset κ} {U V A B : Finset ι}

namespace Contact
variable (C : Contact (D:=D) r X s f G U V)

include C in
theorem oriented (hA : A.Nonempty) (hB : B.Nonempty)
    (hab : ∀ i ∈ A, ∀ j ∈ B, (i ∈ U ∧ j ∈ V) ∨ (i ∈ V ∧ j ∈ U))
    (hf : Fan f G A B) (hg : Fan f G B A) (ho : ∀ i ∈ A, ∀ j ∈ B, X i < X j) :
    D.Square s r A B := by
  obtain ⟨p,hp⟩ := hA
  obtain ⟨q,hq⟩ := hB
  have hne : ∀ i ∈ A, ∀ j ∈ B, i ≠ j :=
    fun i hi j hj h ↦ (ho i hi j hj).ne (congrArg _ h)
  have he1 : ∀ i ∈ A, ∀ j ∈ B, C.x i j = C.x i q ∧ C.y i j = C.y i q :=
    fun i hi j hj ↦ (C.cut i j q (hne i hi j hj) (hne i hi q hq)
      (fun c hc ↦ hf i hi c hc j hj q hq)).2
  have he2 : ∀ i ∈ A, ∀ j ∈ B, C.x j i = C.x j p ∧ C.y j i = C.y j p :=
    fun i hi j hj ↦ (C.cut j i p (hne i hi j hj).symm (hne p hp j hj).symm
      (fun c hc ↦ hg j hj c hc i hi p hp)).2
  obtain ⟨i,hi,hm⟩ := exists_max_image A (fun i ↦ C.x i q) (show A.Nonempty from ⟨p,hp⟩)
  obtain ⟨k,hk,hn⟩ := exists_max_image A (fun k ↦ C.y k q) (show A.Nonempty from ⟨p,hp⟩)
  have hcross := fun u hu v hv ↦ C.cross u v (hab u hu v hv) (ho u hu v hv)
  have hstep : ∀ j ∈ B, C.x i q + s ≤ C.x j p ∧ C.y k q + s ≤ C.y j p := by
    intro j hj
    have hu := (hcross i hi j hj).1
    have hv := (hcross k hk j hj).2.1
    rw [(he1 i hi j hj).1,(he2 i hi j hj).1] at hu
    rw [(he1 k hk j hj).2,(he2 k hk j hj).2] at hv
    exact ⟨hu,hv⟩
  refine ⟨C.x i q,C.y k q,(hstep q hq).1.trans (hcross p hp q hq).2.2.1,
    (hstep q hq).2.trans (hcross p hp q hq).2.2.2.1,?_,?_⟩
  · intro u hu h
    exact (hcross u hu q hq).2.2.2.2.1
      (D.lower r u (Nat.succ_le_succ (hm u hu)) (Nat.succ_le_succ (hn u hu)) h)
  · intro j hj
    exact D.lower r j (hstep j hj).1 (hstep j hj).2 (hcross p hp j hj).2.2.2.2.2

include C in
theorem square (hX : Function.Injective X) (hdis : Disjoint U V)
    (ha : A ⊆ U) (hb : B ⊆ V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : Fan f G A B) (hg : Fan f G B A) :
    D.Square s r A B ∨ D.Square s r B A := by
  have hne : ∀ i ∈ A, ∀ j ∈ B, i ≠ j :=
    fun i hi j hj h ↦ disjoint_left.mp hdis (ha hi) (h.symm ▸ hb hj)
  have hnx : ∀ i ∈ A, ∀ j ∈ B, X i ≠ X j :=
    fun i hi j hj h ↦ hne i hi j hj (hX h)
  obtain ⟨p,hp⟩ := hA
  obtain ⟨q,hq⟩ := hB
  have he : ∀ i ∈ A, ∀ j ∈ B, X i < X j ↔ X p < X q := by
    intro i hi j hj
    have e1 := (C.cut i j q (hne i hi j hj) (hne i hi q hq)
      (fun c hc ↦ hf i hi c hc j hj q hq)).1
    have e2 := (C.cut q i p (hne i hi q hq).symm (hne p hp q hq).symm
      (fun c hc ↦ hg q hq c hc i hi p hp)).1
    rw [e1]
    constructor
    · exact fun h ↦ lt_of_le_of_ne (le_of_not_gt (mt e2.mpr h.not_gt)) (hnx p hp q hq)
    · exact fun h ↦ lt_of_le_of_ne (le_of_not_gt (mt e2.mp h.not_gt)) (hnx i hi q hq)
  by_cases h : X p < X q
  · exact Or.inl (C.oriented ⟨_,hp⟩ ⟨_,hq⟩ (fun _ hi _ hj ↦ Or.inl ⟨ha hi,hb hj⟩)
      hf hg (fun i hi j hj ↦ (he i hi j hj).mpr h))
  · exact Or.inr (C.oriented ⟨_,hq⟩ ⟨_,hp⟩ (fun _ hi _ hj ↦ Or.inr ⟨hb hi,ha hj⟩)
      hg hf (fun j hj i hi ↦ lt_of_le_of_ne (le_of_not_gt (mt (he i hi j hj).mp h))
        (hnx i hi j hj).symm))

include C in
theorem separates [Fintype J] [DecidableEq J] {l b n : ℕ}
    (hs : 0 < s) (hX : Function.Injective X) (hdis : Disjoint U V)
    (ha : D.A r ≤ b) (hb : D.B r ≤ b)
    (hG : ∀ x, (G x).card ≤ l) (hu : U.card ≤ 2^n) (hv : V.card ≤ 2^n) :
    ∃ E : Finset κ, E.card ≤ expense (Palette b) l n ∧ D.Separates f E s U V := by
  obtain ⟨E,hE,h⟩ := prepare_fans (D.label b r) f hG hu hv
  refine ⟨E,hE,?_⟩
  intro A hAU B hBV hA hB hfa hfb
  obtain ⟨M,hm,N,hn,hM,hN,hc,hd,hf,hg⟩ := h A hAU B hBV hA hB hfa hfb
  rcases C.square hX hdis hm hn hM hN hf hg with hsq|hsq
  · exact D.apart_of_square (D.transfer_square hs ha hb hc hd hsq) hB
  · exact D.apart_symm (D.apart_of_square (D.transfer_square hs ha hb hd hc hsq) hA)

end Contact

end Mesh838.Corridor
