import Masks.Words

/-! A difference of masks forces a gap of two in the expanded prefixes. -/
namespace LowerHalf.Masks
open Finset

lemma mask_start (j : ℕ) (s : List ℕ) {i : ℕ} (h : i < 2*j+2) :
    (mask (j::s))[i]? = some true := by
  rw [mask,markDigit,List.append_assoc,List.getElem?_append_left (by simpa using h)]
  exact List.getElem?_replicate_of_lt h

lemma mask_end (j : ℕ) (s : List ℕ) :
    (mask (j::s))[2*j+2]? = some false := by
  rw [mask,markDigit,List.append_assoc,List.getElem?_append_right (by simp)]
  simp

lemma mask_next (j : ℕ) (s : List ℕ) (i : ℕ) :
    (mask (j::s))[2*j+3+i]? = (mask s)[i]? := by
  have he : (markDigit j).length = 2*j+3 := by simp [markDigit, Nat.add_assoc]
  rw [mask,List.getElem?_append_right (by omega),he,Nat.add_sub_cancel_left]

lemma gap_end {j k : ℕ} (hjk : j < k) {z v : ℕ} (hz : z ≤ 2*j) (hv : v ≤ 2*k)
    (u w : List Bool) :
    ((digit j z ++ u).take (2*j+3)).count true + 2 ≤
      ((digit k v ++ w).take (2*j+3)).count true := by
  have hj := digit_data hz
  have hh : (run k v).length = 2*k+1 := by simp [run]; omega
  have hl : 2*j+3 ≤ (run k v).length := by omega
  rw [List.take_left' hj.1, hj.2.1,digit,List.append_assoc,List.take_append_of_le_length hl]
  have hsum : ∀ a : List Bool, a.count true + a.count false = a.length := by
    intro a
    induction a with
    | nil => rfl
    | cons b s ih => cases b <;> simp <;> omega
  have h₁ := hsum ((run k v).take (2*j+3))
  rw [List.length_take,min_eq_left hl] at h₁
  have h₂ : (run k v).count false = 1 := by simp [run, List.count_replicate]
  have h₃ := congrArg (List.count false) (List.take_append_drop (2*j+3) (run k v))
  rw [List.count_append,h₂] at h₃
  omega

theorem mask_gap {s t : List ℕ} {u w : List Bool} (hu : u ∈ choices s)
    (hw : w ∈ choices t) {i : ℕ} (h₀ : (mask s)[i]? = some false)
    (h₁ : (mask t)[i]? = some true)
    (he : ∀ z < i, (mask s)[z]? = (mask t)[z]?) :
    (u.take (i+1)).count true + 2 ≤ (w.take (i+1)).count true := by
  induction s generalizing t u w i with
  | nil => simp [mask] at h₀
  | cons j s ih =>
    cases t with
    | nil => simp [mask] at h₁
    | cons k t =>
      obtain ⟨z,hz,u',hu',rfl⟩ := mem_choices.mp hu
      obtain ⟨v,hv,w',hw',rfl⟩ := mem_choices.mp hw
      have hi : 2*j+2 ≤ i := by
        by_contra! h
        rw [mask_start j s h] at h₀
        contradiction
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have heq : i = 2*j+2 := by
          by_contra h
          have hg := he (2*j+2) (by omega)
          rw [mask_end,mask_start k t (by omega)] at hg
          contradiction
        rw [heq]
        exact gap_end hjk hz hv u' w'
      · subst k
        have hne : i ≠ 2*j+2 := by
          rintro rfl
          rw [mask_end] at h₁
          contradiction
        let r := i - (2*j+3)
        have hi' : i = 2*j+3+r := by unfold r; omega
        rw [hi',mask_next] at h₀ h₁
        have htail : ∀ z < r, (mask s)[z]? = (mask t)[z]? := by
          intro z hh
          rw [← mask_next j s,← mask_next j t]
          exact he _ (by omega)
        have hind := ih hu' hw' h₀ h₁ htail
        have hx := digit_data hz
        have hy := digit_data hv
        have step {a : List Bool} (hs : a.length = 2*j+3) (b : List Bool) :
            (a ++ b).take (i+1) = a ++ b.take (r+1) := by
          rw [show i+1 = a.length + (r+1) by omega,List.take_length_add_append]
        rw [step hx.1,step hy.1,List.count_append,List.count_append,hx.2.1,hy.2.1]
        omega
      · have hg := he (2*k+2) (by omega)
        rw [mask_start j s (by omega),mask_end] at hg
        contradiction

end LowerHalf.Masks
