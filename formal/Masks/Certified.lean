import Masks.Stock

/-! Exact parameters of the finite code used in the proof. -/
namespace LowerHalf.Masks

set_option exponentiation.threshold 1024 in
lemma add_symbol (j x y u v : ℕ) {a p b : ℕ}
    (h : Stock (j+1) (y*512) a p b)
    (hx : 0 < x) (hy : 0 < y) (hu : 19 ≤ 16*u)
    (hsize : (x+y)*512+1 ≤ 2^19)
    (hc : 2^u * (x^x*y^y)^32 ≤ ((x+y)^(x+y))^32)
    (hv : 2^v ≤ (2*j+1)^(x*32)) :
    Stock j ((x+y)*512) (16*u-19+a) (j*(x*512)+p) (16*v+b) := by
  have hc' := choose_cert x y u hx hy hu hsize hc
  rw [Nat.add_mul] at hc' ⊢
  apply enlarge h _ _ _ hc'
  have hv' := Nat.pow_le_pow_left hv 16
  rw [← pow_mul, ← pow_mul, Nat.mul_comm v 16, Nat.mul_assoc x] at hv'
  exact hv'

def nSym : ℕ := 512000
def nIndex : ℕ := 745984
def aBits : ℕ := 1217311
def bBits : ℕ := 752240
def span : ℕ := 3027968

set_option maxHeartbeats 1600000 in
set_option exponentiation.threshold 50000 in
theorem certified : Stock 0 nSym aBits nIndex bBits := by
  have h11 := enlarge (empty_stock 12) 512 0 2304
    (by rw [Nat.add_zero,Nat.choose_self]; decide) (by decide +kernel)
  have h10 := add_symbol 10 1 1 64 140 h11
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h9 := add_symbol 9 2 2 128 271 h10
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h8 := add_symbol 8 4 4 256 523 h9
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h7 := add_symbol 7 8 8 512 1000 h8
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h6 := add_symbol 6 15 16 991 1776 h7
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h5 := add_symbol 5 28 31 1884 3099 h6
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := add_symbol 4 52 59 3541 5274 h5
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := add_symbol 3 95 111 6563 8534 h4
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := add_symbol 2 167 206 11841 12408 h3
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := add_symbol 1 273 373 20313 13846 h2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h0 := add_symbol 0 354 646 30002 0 h1
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h0

end LowerHalf.Masks
