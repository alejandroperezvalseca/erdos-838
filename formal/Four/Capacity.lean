import Four.Supply
import Mathlib.Data.Fintype.Basic

/-! A finite entropy certificate. Every numerical inequality is kernel checked. -/
namespace LowerHalf.Four
open Finset

def denom : ℕ :=
  326^326 * (284^284 * (174^174 * (99^99 *
  (54^54 * (28^28 * (15^15 * (7^7 * (4^4 * (2^2 * (1^1 * (1)))))))))))
def product (q : ℕ) :=
  ticket q 0^326 * (ticket q 1^284 * (ticket q 2^174 * (ticket q 3^99 *
  (ticket q 4^54 * (ticket q 5^28 * (ticket q 6^15 * (ticket q 7^7 *
  (ticket q 8^4 * (ticket q 9^2 * (ticket q 10^1 * (ticket q 11)))))))))))

set_option exponentiation.threshold 5000 in
theorem entropy : 2^4775 * denom^2 ≤ (995^995)^2 := by decide +kernel

theorem supply (q t : ℕ) (ht : t ≤ 206389) :
    Supply q 0 t 995 1495 11 denom (product q) := by
  have h11 := single q t 11
  have h10 := step (j:=10) h11 1 (by decide) (by omega)
  have h9 := step (j:=9) h10 2 (by decide) (by omega)
  have h8 := step (j:=8) h9 4 (by decide) (by omega)
  have h7 := step (j:=7) h8 7 (by decide) (by omega)
  have h6 := step (j:=6) h7 15 (by decide) (by omega)
  have h5 := step (j:=5) h6 28 (by decide) (by omega)
  have h4 := step (j:=4) h5 54 (by decide) (by omega)
  have h3 := step (j:=3) h4 99 (by decide) (by omega)
  have h2 := step (j:=2) h3 174 (by decide) (by omega)
  have h1 := step (j:=1) h2 284 (by decide) (by omega)
  have h0 := step (j:=0) h1 326 (by decide) (by omega)
  exact h0

theorem abundant {t c : ℕ} (ht : 2288 ≤ t)
    (h : (995^995)^t ≤ (2^28)^11*c*denom^t) : 2^(2387*t) ≤ c := by
  have hpos : 0 < denom := by decide +kernel
  have h₀ := Nat.pow_le_pow_left entropy t
  rw [mul_pow, ← pow_mul (2:ℕ) 4775 t, ← pow_mul denom 2 t, ← pow_mul (995^995:ℕ) 2 t] at h₀
  have h₁ := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow, ← pow_mul (995^995:ℕ) t 2, ← pow_mul denom t 2,
    ← pow_mul (2:ℕ) 28 11, ← pow_mul (2:ℕ) (28*11) 2, Nat.mul_comm t 2] at h₁
  have h₂ : 2^(4775*t) ≤ 2^(28*11*2)*c^2 :=
    Nat.le_of_mul_le_mul_right (h₀.trans h₁) (Nat.pow_pos hpos)
  have h₃ : (2^(2387*t))^2 ≤ c^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(28*11*2) by positivity)
    rw [← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28*11*2+2387*t*2 ≤ 4775*t)).trans h₂
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) h₃

inductive Scale
  | one | two | four | eight
  deriving DecidableEq

namespace Scale

instance : Fintype Scale := ⟨{one,two,four,eight},fun a => by cases a <;> decide⟩

def q : Scale → ℕ
  | one => 1 | two => 2 | four => 4 | eight => 8
def copies : Scale → ℕ
  | one => 206389 | two => 43673 | four => 9794 | eight => 2288
def rate : Scale → ℕ
  | one => 1516 | two => 3582 | four => 7987 | eight => 17099

set_option exponentiation.threshold 20000 in
set_option maxHeartbeats 600000 in
theorem capacity (s : Scale) : 2^s.rate ≤ product s.q := by
  cases s <;> decide +kernel

def early (s : Scale) := 2387*s.copies
def factor : Scale → ℕ
  | one => 8 | two => 4 | four => 2 | eight => 1
def late (s : Scale) := 39108608*s.factor
def span (s : Scale) := 5975*s.q*s.copies
def cost (s : Scale) := 2*s.q

theorem lists (s : Scale) :
    ∃ S : Finset (List ℕ), 2^s.early ≤ #S ∧
      ∀ a ∈ S, a.length = 995*s.copies ∧ a.sum = 1495*s.copies ∧
        2^s.late ≤ ways s.q a := by
  obtain ⟨S,hS,hs⟩ := supply s.q s.copies (by cases s <;> decide)
  refine ⟨S,abundant (by cases s <;> decide) hS,?_⟩
  intro a ha
  obtain ⟨hl,hp,hb,_⟩ := hs a ha
  refine ⟨hl,hp,?_⟩
  rw [hb]
  have h₁ := Nat.pow_le_pow_left s.capacity s.copies
  rw [← pow_mul] at h₁
  exact (Nat.pow_le_pow_right (by decide) (by cases s <;> decide)).trans h₁

end Scale
end LowerHalf.Four
