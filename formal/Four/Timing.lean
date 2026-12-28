import Four.Capacity

/-! Four rounds retaining (1 - 32⁻⁴) of the virtual information. -/
namespace LowerHalf.Four

abbrev Idx (t : ℕ) := Fin (33825*t)
def unit := 39108608
def size (t : ℕ) := unit*(1048575*t)
def virtual (t : ℕ) := unit*(1048576*t)

variable {t : ℕ}

/-- The remaining information in multiples of 16 units at an early decision. -/
def volume (i : Idx t) :=
  i.val + 1 + (if i.val < t then t else if i.val < 33*t then 31*t
                 else if i.val < 1057*t then 991*t else 31711*t)

lemma volume_le (i : Idx t) : volume i ≤ 65536*t := by
  unfold volume; split_ifs <;> omega

lemma volume_pos (i : Idx t) : 0 < volume i := by
  unfold volume; omega

def first (i : Idx t) := unit*(1048576*t-16*volume i)
def later (i : Idx t) (s : Scale) := unit*(1048576*t-s.factor*volume i)
def before : Scale → ℕ
  | .one => 0 | .two => 492650543 | .four => 596897994 | .eight => 620276272

lemma prior (i : Idx t) (s : Scale) : first i < later i s := by
  have hh := volume_le i
  have hl := volume_pos i
  cases s <;> simp only [first,later,Scale.factor,unit] <;> omega

def During (t l : ℕ) :=
  (∃ i : Idx t, l < 16*volume i ∧ 16*volume i ≤ l+16) ∨
    ∃ (i : Idx t) (s : Scale), l < s.factor*volume i ∧ s.factor*volume i ≤ l+s.factor

lemma round_cover {m l : ℕ} (hm : ∀ v, m < v → v ≤ 2*m → ∃ i : Idx t, volume i = v)
    (hl : m ≤ l) (hu : l < 32*m) : During t l := by
  by_cases a : l < 2*m
  · obtain ⟨i,hi⟩ := hm (l+1) (by omega) (by omega)
    exact .inr ⟨i,.eight,by simp [Scale.factor,hi]⟩
  by_cases b : l < 4*m
  · obtain ⟨i,hi⟩ := hm (l/2+1) (by omega) (by omega)
    exact .inr ⟨i,.four,by simp only [Scale.factor,hi]; omega⟩
  by_cases c : l < 8*m
  · obtain ⟨i,hi⟩ := hm (l/4+1) (by omega) (by omega)
    exact .inr ⟨i,.two,by simp only [Scale.factor,hi]; omega⟩
  by_cases d : l < 16*m
  · obtain ⟨i,hi⟩ := hm (l/8+1) (by omega) (by omega)
    exact .inr ⟨i,.one,by simp only [Scale.factor,hi]; omega⟩
  obtain ⟨i,hi⟩ := hm (l/16+1) (by omega) (by omega)
  exact .inl ⟨i,by rw [hi]; omega⟩

lemma cover (l : ℕ) (hl : t ≤ l) (hu : l < 1048576*t) : During t l := by
  by_cases h₁ : l < 32*t
  · apply round_cover _ hl h₁
    intro v hv h
    refine ⟨⟨v-t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  by_cases h₂ : l < 1024*t
  · apply round_cover (m:=32*t) _ (by omega) (by omega)
    intro v hv h
    refine ⟨⟨v-31*t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  by_cases h₃ : l < 32768*t
  · apply round_cover (m:=1024*t) _ (by omega) (by omega)
    intro v hv h
    refine ⟨⟨v-991*t-1,by omega⟩,?_⟩
    unfold volume; dsimp only; split_ifs <;> omega
  apply round_cover (m:=32768*t) _ (by omega) (by omega)
  intro v hv h
  refine ⟨⟨v-31711*t-1,by omega⟩,?_⟩
  unfold volume; dsimp only; split_ifs <;> omega

lemma unpack (k a : ℕ) (h : a ≤ k ∧ k < a+16*unit) :
    ∃ (s : Scale) (z : Fin s.early), k = a+before s+z.val := by
  have aux (s : Scale) (hs : a+before s ≤ k ∧ k < a+before s+s.early) :
      ∃ (s : Scale) (z : Fin s.early), k = a+before s+z.val :=
    ⟨s,⟨k-(a+before s),by omega⟩,by dsimp only; omega⟩
  unfold unit at h
  by_cases h₁ : k < a+492650543
  · apply aux .one; simp only [before, Scale.early,Scale.copies]; omega
  by_cases h₂ : k < a+596897994
  · apply aux .two; simp only [before, Scale.early,Scale.copies]; omega
  by_cases h₃ : k < a+620276272
  · apply aux .four; simp only [before, Scale.early,Scale.copies]; omega
  apply aux .eight; simp only [before, Scale.early,Scale.copies]; omega

lemma locate (k : ℕ) (hk : k < size t) :
    (∃ (i : Idx t) (s : Scale) (j : Fin s.early), k = first i + before s + j.val) ∨
    (∃ (i : Idx t) (s : Scale) (j : Fin s.late), k = later i s + j.val) := by
  let l := 1048576*t-1-k/unit
  have hl : t ≤ l ∧ l < 1048576*t := by
    unfold size unit at hk; unfold l unit; omega
  unfold size unit at hk
  rcases cover _ hl.1 hl.2 with ⟨i,hu,hd⟩ | ⟨i,s,hu,hd⟩
  · left; refine ⟨i, unpack k (first i) ?_⟩
    unfold l unit at hu hd; unfold first unit; omega
  · right
    have hh : later i s ≤ k ∧ k < later i s + s.late := by
      unfold l unit at hu hd
      unfold later unit Scale.late
      cases s <;> simp only [Scale.factor] at hu hd ⊢ <;> omega
    exact ⟨i,s,⟨k-later i s,by omega⟩,by dsimp only; omega⟩

end LowerHalf.Four
