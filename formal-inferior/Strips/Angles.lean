import Strips.Lines
import Strips.Contacts

/-! Finite thresholds for the two monotone rank functions of the slope. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real Erdos838
open scoped Classical EuclideanGeometry

variable {ι : Type*}

def vertical (p : ℝ²) : Line := ⟨1,0,-p 0⟩

def ray (p : ℝ²) (u t : ℝ) : Line := ⟨-t,u,t*p 0-u*p 1⟩

theorem rev_slope (p q : ℝ²) : slope p q = slope q p := by
  unfold Erdos838.slope
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem ray_iff {p q : ℝ²} (h : p 0 < q 0) (u t : ℝ) :
    0 < (ray p u t).eval q ↔ t < u*slope p q := by
  unfold Erdos838.slope
  rw [← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr h)]
  simp only [Line.eval,ray]
  constructor <;> intro he <;> linarith

theorem ray_iff_neg {p q : ℝ²} (h : q 0 < p 0) (u t : ℝ) :
    0 < (ray p (-u) (-t)).eval q ↔ t < u*slope p q := by
  unfold Erdos838.slope
  rw [← mul_div_assoc,lt_div_iff_of_neg (sub_neg.mpr h)]
  simp only [Line.eval,ray]
  constructor <;> intro he <;> linarith

theorem vertical_iff (P : ι → ℝ²) (i j k : ι)
    (h : test P (vertical (P i)) j = test P (vertical (P i)) k) :
    (P i 0 < P j 0 ↔ P i 0 < P k 0) := by
  simp only [test,decide_eq_decide,Line.eval,vertical,one_mul,zero_mul,add_zero] at h
  constructor
  · intro hj
    have := h.mp (by linarith)
    linarith
  · intro hk
    have := h.mpr (by linarith)
    linarith

theorem angle_test {P : ι → ℝ²} {i j k : ι} {u t : ℝ}
    (hj : P i 0 ≠ P j 0) (hk : P i 0 ≠ P k 0)
    (hv : P i 0 < P j 0 ↔ P i 0 < P k 0)
    (hp : test P (ray (P i) u t) j = test P (ray (P i) u t) k)
    (hn : test P (ray (P i) (-u) (-t)) j = test P (ray (P i) (-u) (-t)) k) :
    (t < u*slope (P i) (P j) ↔ t < u*slope (P i) (P k)) := by
  simp only [test,decide_eq_decide] at hp hn
  by_cases h : P i 0 < P j 0
  · rw [← ray_iff h,← ray_iff (hv.mp h)]
    exact hp
  · rw [← ray_iff_neg (lt_of_le_of_ne (le_of_not_gt h) hj.symm),
      ← ray_iff_neg (lt_of_le_of_ne (le_of_not_gt (mt hv.mpr h)) hk.symm)]
    exact hn

theorem one_coordinate [Fintype ι] (P : ι → ℝ²) (i : ι) (u : ℝ)
    (w : ι → ℕ) {b : ℕ} (hw : ∀ j, w j ≤ b)
    (hmono : ∀ j k, u*slope (P i) (P j) ≤ u*slope (P i) (P k) → w k ≤ w j) :
    ∃ C : Finset Line, C.card ≤ 2*(b+1) ∧
      ∀ j k, P i 0 ≠ P j 0 → P i 0 ≠ P k 0 →
        (P i 0 < P j 0 ↔ P i 0 < P k 0) →
        (∀ l ∈ C, test P l j = test P l k) → w j = w k := by
  let z := fun j ↦ u*slope (P i) (P j)
  have he : ∀ n : ℕ, ∃ t : ℝ, ∀ j k, n ≤ w j → w k < n → z j ≤ t ∧ t < z k := by
    intro n
    let A := univ.filter (fun j ↦ n ≤ w j)
    rcases A.eq_empty_or_nonempty with h|h
    · refine ⟨0,fun j _ hj _ ↦ ?_⟩
      have hh : j ∈ A := mem_filter.mpr ⟨mem_univ _,hj⟩
      rw [h] at hh
      simp at hh
    obtain ⟨v,hv,hm⟩ := exists_max_image A z h
    refine ⟨z v,?_⟩
    intro j k hj hk
    refine ⟨hm j (mem_filter.mpr ⟨mem_univ _,hj⟩),lt_of_not_ge ?_⟩
    intro hk'
    exact hk.not_ge (((mem_filter.mp hv).2).trans (hmono k v hk'))
  choose t ht using he
  let C := (range (b+1)).image (fun n ↦ ray (P i) u (t n)) ∪
    (range (b+1)).image (fun n ↦ ray (P i) (-u) (-(t n)))
  refine ⟨C, (card_union_le _ _).trans ?_, ?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le)
  intro j k hj hk hv hf
  have hb : ∀ n ≤ b, (t n < z j ↔ t n < z k) := by
    intro n hn
    have hr : n ∈ range (b+1) := mem_range.mpr (by omega)
    exact angle_test hj hk hv
      (hf _ (mem_union_left _ (mem_image_of_mem _ hr)))
      (hf _ (mem_union_right _ (mem_image_of_mem _ hr)))
  rcases lt_trichotomy (w j) (w k) with h|h|h
  · obtain ⟨h1,h2⟩ := ht (w k) k j le_rfl h
    exact False.elim (h1.not_gt ((hb _ (hw k)).mp h2))
  · exact h
  · obtain ⟨h1,h2⟩ := ht (w j) j k le_rfl h
    exact False.elim (h1.not_gt ((hb _ (hw j)).mpr h2))

def arity (b : ℕ) := 1 + 2*(b+1) + 2*(b+1)

theorem markers [Fintype ι] {P : ι → ℝ²} (hdx : ∀ i j, i ≠ j → P i 0 ≠ P j 0)
    (x y : ι → ι → ℕ) {b : ℕ} (hx : ∀ i j, x i j ≤ b) (hy : ∀ i j, y i j ≤ b)
    (hx' : ∀ i j k, slope (P i) (P j) ≤ slope (P i) (P k) → x i k ≤ x i j)
    (hy' : ∀ i j k, slope (P i) (P k) ≤ slope (P i) (P j) → y i k ≤ y i j) :
    ∃ G : ι → Finset Line, (∀ i, (G i).card ≤ arity b) ∧
    ∀ i j k, i ≠ j → i ≠ k → (∀ c ∈ G i, test P c j = test P c k) →
      (P i 0 < P j 0 ↔ P i 0 < P k 0) ∧ x i j = x i k ∧ y i j = y i k := by
  choose A ha hA using fun i ↦ one_coordinate P i 1 (x i) (hx i)
    (fun j k h ↦ hx' i j k (by simpa using h))
  choose B hb hB using fun i ↦ one_coordinate P i (-1) (y i) (hy i)
    (fun j k h ↦ hy' i j k (by simpa using h))
  let G := fun i ↦ ({vertical (P i)} ∪ A i) ∪ B i
  refine ⟨G,?_,?_⟩
  · intro i
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (by simp) (ha i))) (hb i))
  intro i j k hj hk h
  have he := vertical_iff P i j k (h (vertical (P i)) (by simp [G]))
  exact ⟨he,hA i j k (hdx _ _ hj) (hdx _ _ hk) he
    (fun c hc ↦ h c (mem_union_left _ (mem_union_right _ hc))),
    hB i j k (hdx _ _ hj) (hdx _ _ hk) he (fun c hc ↦ h c (mem_union_right _ hc))⟩

end Mesh838.Corridor
