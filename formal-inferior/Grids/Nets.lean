module
public import Grids.Grid

@[expose] public section
/-! Translates of a square grid, with their square-covering radii. -/
noncomputable section
namespace Mesh838
open Real

def Sq (a u v : ℝ) : Test :=
  fun x y ↦ OnAxis a u x ∧ OnAxis a v y

def Trio (a u v : ℝ) : Test :=
  fun x y ↦ Sq a u v x y ∨ Sq a (u+a/3) (v+a/3) x y ∨
    Sq a (u+2*a/3) (v+2*a/3) x y

def Duo (a u v : ℝ) : Test :=
  fun x y ↦ Trio a u v x y ∨ Trio a (u+a/2) v x y

def Hits (a u z h : ℝ) : Prop :=
  ∃ x, z < x ∧ x ≤ z+h ∧ OnAxis a u x

def Covers (net : Test) (h : ℝ) : Prop :=
  ∀ z t, ∃ x y, z < x ∧ x ≤ z+h ∧ t < y ∧ y ≤ t+h ∧ net x y

theorem hits_axis {a : ℝ} (ha : 0 < a) (u z : ℝ) : Hits a u z a := by
  let k := ⌊(z-u)/a⌋
  have h1 := (le_div_iff₀ ha).mp (Int.floor_le ((z-u)/a))
  have h2 := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((z-u)/a))
  refine ⟨u + a * ((k:ℝ)+1), ?_, ?_, k+1, ?_⟩
  · dsimp [k]; linarith
  · dsimp [k]; linarith
  · push_cast; rfl

theorem hits_pair {a : ℝ} (ha : 0 < a) (u z : ℝ) {v : ℝ}
    (hv : u+a/3 ≤ v) (hv' : v ≤ u+2*a/3) :
    Hits a u z (2*a/3) ∨ Hits a v z (2*a/3) := by
  obtain ⟨x, hl, hr, i, hi⟩ := hits_axis ha u z
  by_cases h : x ≤ z+2*a/3
  · exact Or.inl ⟨x, hl, h, i, hi⟩
  · right
    refine ⟨x - a + (v-u), by linarith, by linarith, i-1, ?_⟩
    push_cast; rw [hi]; ring

theorem hits_half {a : ℝ} (ha : 0 < a) (u z : ℝ) :
    Hits a u z (a/2) ∨ Hits a (u+a/2) z (a/2) := by
  obtain ⟨x, hl, hr, i, hi⟩ := hits_axis ha u z
  by_cases h : x ≤ z+a/2
  · exact Or.inl ⟨x, hl, h, i, hi⟩
  · right
    refine ⟨x-a/2, by linarith, by linarith, i-1, ?_⟩
    push_cast; rw [hi]; ring

theorem hits_row {a : ℝ} (ha : 0 < a) (u z : ℝ) :
    Hits a u z (a/2) ∨ Hits a (u+a/3) z (a/2) ∨ Hits a (u+2*a/3) z (a/2) := by
  obtain ⟨x, hl, hr, i, hi⟩ := hits_axis ha u z
  by_cases h : x ≤ z+a/2
  · exact Or.inl ⟨x, hl, h, i, hi⟩
  · right
    by_cases h' : x ≤ z+2*a/3
    · right
      refine ⟨x-a/3, by linarith, by linarith, i-1, ?_⟩
      push_cast; rw [hi]; ring
    · left
      refine ⟨x-2*a/3, by linarith, by linarith, i-1, ?_⟩
      push_cast; rw [hi]; ring

theorem covers_sq {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    Covers (Sq a u v) a := by
  intro z t
  obtain ⟨x, hl, hr, hx⟩ := hits_axis ha u z
  obtain ⟨y, hb, ht, hy⟩ := hits_axis ha v t
  exact ⟨x, y, hl, hr, hb, ht, hx, hy⟩

theorem covers_trio {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    Covers (Trio a u v) (2*a/3) := by
  intro z t
  have h1 := hits_pair ha u z (v:=u+a/3) le_rfl (by linarith)
  have h2 := hits_pair ha u z (v:=u+2*a/3) (by linarith) le_rfl
  have h3 := hits_pair ha (u+a/3) z (v:=u+2*a/3) (by linarith) (by linarith)
  have k1 := hits_pair ha v t (v:=v+a/3) le_rfl (by linarith)
  have k2 := hits_pair ha v t (v:=v+2*a/3) (by linarith) le_rfl
  have k3 := hits_pair ha (v+a/3) t (v:=v+2*a/3) (by linarith) (by linarith)
  have e : (Hits a u z (2*a/3) ∧ Hits a v t (2*a/3)) ∨
      (Hits a (u+a/3) z (2*a/3) ∧ Hits a (v+a/3) t (2*a/3)) ∨
      (Hits a (u+2*a/3) z (2*a/3) ∧ Hits a (v+2*a/3) t (2*a/3)) := by
    rcases h1 with h1|h1
    · rcases k1 with k1|k1
      · exact .inl ⟨h1,k1⟩
      · rcases h3 with h3|h3
        · exact .inr (.inl ⟨h3,k1⟩)
        · rcases k2 with k2|k2
          · exact .inl ⟨h1,k2⟩
          · exact .inr (.inr ⟨h3,k2⟩)
    · rcases k3 with k3|k3
      · exact .inr (.inl ⟨h1,k3⟩)
      · rcases h2 with h2|h2
        · rcases k1 with k1|k1
          · exact .inl ⟨h2,k1⟩
          · exact .inr (.inl ⟨h1,k1⟩)
        · exact .inr (.inr ⟨h2,k3⟩)
  rcases e with ⟨⟨x, l, r, hx⟩, y, b, d, hy⟩ | ⟨⟨x, l, r, hx⟩, y, b, d, hy⟩ |
    ⟨⟨x, l, r, hx⟩, y, b, d, hy⟩
  · exact ⟨x, y, l, r, b, d, .inl ⟨hx,hy⟩⟩
  · exact ⟨x, y, l, r, b, d, .inr (.inl ⟨hx,hy⟩)⟩
  · exact ⟨x, y, l, r, b, d, .inr (.inr ⟨hx,hy⟩)⟩

theorem covers_duo {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    Covers (Duo a u v) (a/2) := by
  intro z t
  rcases hits_row ha v t with ⟨y,l,r,hy⟩|⟨y,l,r,hy⟩|⟨y,l,r,hy⟩
  · rcases hits_half ha u z with ⟨x,b,d,hx⟩|⟨x,b,d,hx⟩
    · exact ⟨x,y,b,d,l,r,.inl (.inl ⟨hx,hy⟩)⟩
    · exact ⟨x,y,b,d,l,r,.inr (.inl ⟨hx,hy⟩)⟩
  · rcases hits_half ha (u+a/3) z with ⟨x,b,d,hx⟩|⟨x,b,d,hx⟩
    · exact ⟨x,y,b,d,l,r,.inl (.inr (.inl ⟨hx,hy⟩))⟩
    · rw [show u+a/3+a/2 = u+a/2+a/3 by ring] at hx
      exact ⟨x,y,b,d,l,r,.inr (.inr (.inl ⟨hx,hy⟩))⟩
  · rcases hits_half ha (u+2*a/3) z with ⟨x,b,d,hx⟩|⟨x,b,d,hx⟩
    · exact ⟨x,y,b,d,l,r,.inl (.inr (.inr ⟨hx,hy⟩))⟩
    · rw [show u+2*a/3+a/2 = u+a/2+2*a/3 by ring] at hx
      exact ⟨x,y,b,d,l,r,.inr (.inr (.inr ⟨hx,hy⟩))⟩


theorem half_split {a u x : ℝ} (h : OnAxis (a/2) u x) :
    OnAxis a u x ∨ OnAxis a (u+a/2) x := by
  obtain ⟨k, rfl⟩ := h
  have he : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  rcases he with he | he
  · left; refine ⟨k/2, ?_⟩
    nth_rw 1 [he]
    push_cast; ring
  · right; refine ⟨k/2, ?_⟩
    nth_rw 1 [he]
    push_cast; ring

theorem half_mid {a u x : ℝ} (h : OnAxis (a/2) (u+a/2/3) x) :
    OnAxis (a/2) (u+2*a/3) x := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k-1, ?_⟩
  push_cast; ring

theorem half_trio {a u v x y : ℝ} (h : Trio (a/2) u v x y) :
    Duo a u v x y ∨ Duo a u (v+a/2) x y := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rcases half_split hx with hx|hx <;> rcases half_split hy with hy|hy
    · exact .inl (.inl (.inl ⟨hx,hy⟩))
    · exact .inr (.inl (.inl ⟨hx,hy⟩))
    · exact .inl (.inr (.inl ⟨hx,hy⟩))
    · exact .inr (.inr (.inl ⟨hx,hy⟩))
  · have mx : u+2*a/3+a/2 = u+a/2+2*a/3 := by ring
    have my : v+2*a/3+a/2 = v+a/2+2*a/3 := by ring
    rcases half_split (half_mid hx) with hx|hx <;> rcases half_split (half_mid hy) with hy|hy
    · exact .inl (.inl (.inr (.inr ⟨hx,hy⟩)))
    · rw [my] at hy
      exact .inr (.inl (.inr (.inr ⟨hx,hy⟩)))
    · rw [mx] at hx
      exact .inl (.inr (.inr (.inr ⟨hx,hy⟩)))
    · rw [mx] at hx; rw [my] at hy
      exact .inr (.inr (.inr (.inr ⟨hx,hy⟩)))
  · rw [show 2*(a/2)/3 = a/3 by ring] at hx hy
    have mx : u+a/3+a/2 = u+a/2+a/3 := by ring
    have my : v+a/3+a/2 = v+a/2+a/3 := by ring
    rcases half_split hx with hx|hx <;> rcases half_split hy with hy|hy
    · exact .inl (.inl (.inr (.inl ⟨hx,hy⟩)))
    · rw [my] at hy
      exact .inr (.inl (.inr (.inl ⟨hx,hy⟩)))
    · rw [mx] at hx
      exact .inl (.inr (.inr (.inl ⟨hx,hy⟩)))
    · rw [mx] at hx; rw [my] at hy
      exact .inr (.inr (.inr (.inl ⟨hx,hy⟩)))

end Mesh838
