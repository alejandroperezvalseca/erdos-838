import Four.Words

/-! Prefix separation at the first discrepancy of two masks. -/
namespace LowerHalf.Four

variable {q : ℕ}

lemma initial (q j : ℕ) (s : List ℕ) {i : ℕ} (h : i < stem q j) :
    (mask q (j::s))[i]? = some true := by
  rw [mask,List.getElem?_append_left (by simpa using h)]
  exact List.getElem?_replicate_of_lt h

lemma closing (q j : ℕ) (s : List ℕ) :
    (mask q (j::s))[stem q j]? = some false := by
  rw [mask,List.getElem?_append_right (by simp)]
  simp

lemma after (hq : 0 < q) (j : ℕ) (s : List ℕ) (i : ℕ) :
    (mask q (j::s))[width q j+i]? = (mask q s)[i]? := by
  rw [mask,← successor hq, List.getElem?_append_right (by simp; omega)]
  simp [Nat.add_assoc, Nat.add_comm 1 i]

lemma gap_end (hq : 0 < q) {j k : ℕ} (hjk : j < k) {z v : List Bool}
    (hz : z ∈ cores q j) (hv : v ∈ cores q k) (u w : List Bool) :
    ((digit q z ++ u).take (width q j)).count true + 2*q ≤
      ((digit q v ++ w).take (width q j)).count true := by
  have hj := digit_data hz
  have hk := core_data hv
  have hl : width q j ≤ v.length := (grow hq hjk).trans_eq hk.1.symm
  rw [List.take_left' hj.1, hj.2.1,digit,List.append_assoc,List.take_append_of_le_length hl]
  have h₁ := both (v.take (width q j))
  rw [List.length_take,min_eq_left hl] at h₁
  have h₂ := congrArg (List.count false) (List.take_append_drop (width q j) v)
  rw [List.count_append,hk.2.2] at h₂
  unfold width front at *
  omega

theorem mask_gap (hq : 0 < q) {s t : List ℕ} {u w : List Bool} (hu : u ∈ choices q s)
    (hw : w ∈ choices q t) {i : ℕ} (h₀ : (mask q s)[i]? = some false)
    (h₁ : (mask q t)[i]? = some true)
    (he : ∀ z < i, (mask q s)[z]? = (mask q t)[z]?) :
    (u.take (i+1)).count true + 2*q ≤ (w.take (i+1)).count true := by
  induction s generalizing t u w i with
  | nil => simp [mask] at h₀
  | cons j s ih =>
    cases t with
    | nil => simp [mask] at h₁
    | cons k t =>
      obtain ⟨z,hz,u',hu',rfl⟩ := mem_choices.mp hu
      obtain ⟨v,hv,w',hw',rfl⟩ := mem_choices.mp hw
      have hi : stem q j ≤ i := by
        by_contra! h
        rw [initial q j s h] at h₀
        contradiction
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have heq : i = stem q j := by
          by_contra h
          have hg := he (stem q j) (by omega)
          rw [closing,initial q k t (stem_order hq hjk)] at hg
          contradiction
        rw [heq,successor hq]
        exact gap_end hq hjk hz hv u' w'
      · subst k
        have hne : i ≠ stem q j := by
          rintro rfl
          rw [closing] at h₁
          contradiction
        let r := i - width q j
        have hi' : i = width q j+r := by have := successor hq j; unfold r; omega
        rw [hi',after hq] at h₀ h₁
        have htail : ∀ z < r, (mask q s)[z]? = (mask q t)[z]? := by
          intro z hh
          rw [← after hq j s,← after hq j t]
          exact he _ (by omega)
        have hind := ih hu' hw' h₀ h₁ htail
        have hx := digit_data hz
        have hy := digit_data hv
        have part {a : List Bool} (hs : a.length = width q j) (b : List Bool) :
            (a ++ b).take (i+1) = a ++ b.take (r+1) := by
          rw [show i+1 = a.length + (r+1) by omega,List.take_length_add_append]
        rw [part hx.1,part hy.1,List.count_append,List.count_append,hx.2.1,hy.2.1]
        omega
      · have hkj := stem_order hq hjk
        have hg := he (stem q k) (by omega)
        rw [initial q j s hkj,closing] at hg
        contradiction

end LowerHalf.Four
