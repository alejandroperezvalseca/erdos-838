import LowerHalf.Layer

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
