import Masks.Stock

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
