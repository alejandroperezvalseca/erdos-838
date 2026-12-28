module
public import Strips.Board

@[expose] public section
/-! Conditional information in disjoint sets of traces, with arbitrary side tests. -/
noncomputable section
namespace Mesh838.Corridor
open Finset Real
open scoped Classical

theorem log_pair {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hy : 0 < y) (hz : x+y ≤ z) :
    a * (logb 2 x - logb 2 a) + b * (logb 2 y - logb 2 b) ≤
    (a+b) * (logb 2 z - logb 2 (a+b)) := by
  have hz' := lt_of_lt_of_le (add_pos hx hy) hz
  let v := z / (a+b)
  have hv : 0 < v := div_pos hz' (add_pos ha hb)
  have haux : ∀ {w t : ℝ}, 0 < w → 0 < t →
      w * (log t - log w - log v) ≤ t/v - w := by
    intro w t hw ht
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (div_pos ht hw) hv)) hw.le
    rw [log_div (div_pos ht hw).ne' hv.ne', log_div ht.ne' hw.ne'] at h
    refine h.trans ?_
    rw [mul_sub,mul_one,← mul_div_assoc,mul_div_cancel₀ _ hw.ne']
  have h1 := haux ha hx
  have h2 := haux hb hy
  have h3 : x/v + y/v ≤ a+b := by
    rw [← add_div,div_le_iff₀ hv,show v = z/(a+b) from rfl, mul_div_cancel₀ _ (add_pos ha hb).ne']
    exact hz
  have he : log v = log z - log (a+b) := log_div hz'.ne' (add_pos ha hb).ne'
  simp only [logb,← sub_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by rw [he] at h1 h2; linarith) (log_nonneg (by norm_num))

variable {ι J κ : Type*}

def Flat (f : κ → ι → Bool) (C : Finset κ) (S : Finset ι) : Prop :=
  ∀ c ∈ C, ∀ x ∈ S, ∀ y ∈ S, f c x = f c y

theorem Flat.mono {f : κ → ι → Bool} {C E : Finset κ} {S T : Finset ι}
    (h : Flat f C S) (hc : E ⊆ C) (ht : T ⊆ S) : Flat f E T :=
  fun c hce x hx y hy ↦ h c (hc hce) x (ht hx) y (ht hy)

theorem Flat.single (f : κ → ι → Bool) (C : Finset κ) (x : ι) : Flat f C {x} := by
  intro c hc y hy z hz
  rw [mem_singleton.mp hy,mem_singleton.mp hz]

namespace Board

variable [Fintype J] [DecidableEq J] (D : Board ι J) (f : κ → ι → Bool)
  {S T U V : Finset ι} {C E : Finset κ} {s : ℕ}

def traces (C : Finset κ) (S : Finset ι) (s i j : ℕ) :=
  (S.powerset.filter fun T ↦ T.Nonempty ∧ Flat f C T).biUnion (fun T ↦ D.box T s i j)

theorem mem_traces {i j : ℕ} {p : J → Pattern} :
    p ∈ D.traces f C S s i j ↔
      ∃ T ⊆ S, T.Nonempty ∧ Flat f C T ∧ p ∈ D.box T s i j := by
  simp only [traces,mem_biUnion,mem_filter,mem_powerset,and_assoc]

theorem sub_traces (ht : T ⊆ S) (hne : T.Nonempty) (hf : Flat f C T) (s i j : ℕ) :
    D.box T s i j ⊆ D.traces f C S s i j :=
  fun _ hp ↦ (D.mem_traces f).mpr ⟨T,ht,hne,hf,hp⟩

theorem traces_sub (hs : 0 < s) (C : Finset κ) (S : Finset ι) (i j : ℕ) :
    D.traces f C S s i j ⊆ D.box S s i j := by
  intro p hp
  obtain ⟨T,ht,hne,_,h⟩ := (D.mem_traces f).mp hp
  exact D.box_mono hs hne ht _ _ h

theorem trace_mono (he : C ⊆ E) (hu : U ⊆ S) (s i j : ℕ) :
    D.traces f E U s i j ⊆ D.traces f C S s i j := by
  intro p hp
  obtain ⟨T,ht,hne,hf,h⟩ := (D.mem_traces f).mp hp
  exact (D.mem_traces f).mpr ⟨T,ht.trans hu,hne,hf.mono he (Subset.refl _),h⟩

def volume (C : Finset κ) (S : Finset ι) (s i j : ℕ) :=
  ((D.traces f C S s i j).card : ℝ)

theorem volume_pos (hs : 0 < s) (C : Finset κ) (hne : S.Nonempty) (i j : ℕ) :
    0 < D.volume f C S s i j := by
  obtain ⟨x,hx⟩ := hne
  exact (D.box_pos hs {x} i j).trans_le (Nat.cast_le.mpr (card_le_card
    (D.sub_traces f (singleton_subset_iff.mpr hx) (singleton_nonempty _) (Flat.single _ _ _) s i j)))

def Separates (E : Finset κ) (s : ℕ) (U V : Finset ι) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ V, A.Nonempty → B.Nonempty → Flat f E A → Flat f E B → D.Apart s A B

theorem volume_add (he : C ⊆ E) (hu : U ⊆ S) (hv : V ⊆ S) (hd : D.Separates f E s U V)
    {i j : ℕ} (hi : i < s) (hj : j < s) :
    D.volume f E U s i j + D.volume f E V s i j ≤ D.volume f C S s i j := by
  have hdis : Disjoint (D.traces f E U s i j) (D.traces f E V s i j) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨A,ha,hA,hf,h⟩ := (D.mem_traces f).mp hp
    obtain ⟨B,hb,hB,hg,k⟩ := (D.mem_traces f).mp hq
    exact disjoint_left.mp (hd A ha B hb hA hB hf hg i hi j hj) h k
  unfold volume
  rw [← Nat.cast_add,← card_union_of_disjoint hdis]
  exact Nat.cast_le.mpr (card_le_card (union_subset (D.trace_mono f he hu s i j)
    (D.trace_mono f he hv s i j)))

def debit (C : Finset κ) (S : Finset ι) (s : ℕ) :=
  ∑ j ∈ range s, ∑ i ∈ range s, (logb 2 (D.volume f C S s i j) - logb 2 (S.card:ℝ))

theorem debit_eq (C : Finset κ) (S : Finset ι) (s : ℕ) :
    D.debit f C S s = (∑ j ∈ range s, ∑ i ∈ range s,
      logb 2 (D.volume f C S s i j)) - (s:ℝ)^2*logb 2 (S.card:ℝ) := by
  simp only [debit,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_assoc,sq]

theorem debit_add (hs : 0 < s) (he : C ⊆ E) (hu : U ⊆ S) (hv : V ⊆ S)
    (hU : U.Nonempty) (hV : V.Nonempty) (hc : U.card + V.card = S.card)
    (hd : D.Separates f E s U V) :
    (U.card:ℝ)*D.debit f E U s + (V.card:ℝ)*D.debit f E V s ≤
      (S.card:ℝ)*D.debit f C S s := by
  simp only [debit,mul_sum,← sum_add_distrib,← hc,Nat.cast_add]
  refine sum_le_sum (fun j hj ↦ sum_le_sum (fun i hi ↦ ?_))
  exact log_pair (Nat.cast_pos.mpr (card_pos.mpr hU)) (Nat.cast_pos.mpr (card_pos.mpr hV))
    (D.volume_pos f hs E hU _ _) (D.volume_pos f hs E hV _ _)
    (D.volume_add f he hu hv hd (mem_range.mp hi) (mem_range.mp hj))

end Board

end Mesh838.Corridor
