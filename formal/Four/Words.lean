import Four.Supply
import Masks.Words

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
