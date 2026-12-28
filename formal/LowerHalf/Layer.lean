import LowerHalf.Count

/-! Binary constant-weight layers. -/
namespace LowerHalf
open Finset
noncomputable section

def weight {D : ℕ} (a : Bits D) (b : Bool) : ℕ := #{j | a j = b}

structure Layer (g D k : ℕ) where
  word : Bits g → Bits D
  inj : Function.Injective word
  ones : ∀ a, weight (word a) true = k

namespace Layer
variable {g D k : ℕ}

theorem exists_layer (hc : 2^g ≤ D.choose k) : Nonempty (Layer g D k) := by
  let t := powersetCard k (univ : Finset (Fin D))
  have hl : Fintype.card (Bits g) ≤ #t := by simpa [bits_card,t] using hc
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hl
  let u : Bits g → Bits D := fun x j => decide (j ∈ f x)
  have he (x : Bits g) : (univ.filter (fun j => u x j = true)) = f x := by
    ext j
    simp [u]
  refine ⟨u,?_,?_⟩
  · intro x y heq
    apply f.injective
    rw [← he x, ← he y,heq]
  · intro x
    unfold weight
    rw [he x]
    exact (mem_powersetCard.mp (hf ⟨x,rfl⟩)).2

def quota (D k : ℕ) (b : Bool) : ℕ := if b then k else D-k

theorem quota_sum (h : k ≤ D) : quota D k true + quota D k false = D := by
  simp [quota,h]

theorem counts (A : Layer g D k) (x : Bits g) (b : Bool) :
    weight (A.word x) b = quota D k b := by
  cases b
  · have h := (univ : Finset (Fin D)).card_filter_add_card_filter_not
      (fun j => A.word x j = true)
    have h' := A.ones x
    unfold weight at h' ⊢
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    change _ = D-k
    omega
  · exact A.ones _

theorem ordinary (g : ℕ) (h : g+32+1 ≤ 2^32) :
    Nonempty (Layer g (g+32) ((g+32)/2)) := by
  apply exists_layer
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 32)
  rw [← pow_add, Nat.add_comm 32 g, ← Nat.sum_range_choose]
  have hs := sum_le_card_nsmul (range (g+32+1)) (Nat.choose (g+32))
    ((g+32).choose ((g+32)/2)) (fun j _ => Nat.choose_le_middle _ _)
  rw [card_range, smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ h)

theorem skew_exists : Nonempty (Layer 94 100 41) := by
  apply exists_layer
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 41 ≤ 100)]
  decide

def skew : Layer 94 100 41 := Classical.choice skew_exists

/-- Complement one of the two short words, according to the early binary choice. -/
def special (side h : Bool) (x : Bits 94) : Bits 100 :=
  if side = h then skew.word x else fun j => !skew.word x j

theorem special_inj (side h : Bool) : Function.Injective (special side h) := by
  intro x y he
  apply skew.inj
  funext j
  have hh := congrFun he j
  by_cases hs : side = h <;> simpa [special,hs] using hh

def limit (side h b : Bool) : ℕ :=
  if (if side then b else !b) = h then 41 else 59

theorem special_count (side h : Bool) (x : Bits 94) (b : Bool) :
    weight (special side h x) b = limit side h b := by
  have ht := skew.counts x true
  have hf := skew.counts x false
  cases side <;> cases h <;> cases b <;>
    simp [special,limit,weight,quota] at ht hf ⊢ <;> assumption

theorem limit_sum (h b : Bool) : limit false h b + limit true h b = 100 := by
  cases h <;> cases b <;> decide

theorem limit_step (b : Bool) : limit false (!b) b + limit true b b = 82 := by
  cases b <;> decide

end Layer
end
end LowerHalf
