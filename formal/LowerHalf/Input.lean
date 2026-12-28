import LowerHalf.Calendar

/-! Recovering the prefix from the physical binary decisions. -/
namespace LowerHalf.Calendar
open Finset
noncomputable section

def get {n : ℕ} (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

def part {n : ℕ} (x : Bits n) (p d : ℕ) : Bits d := fun j => get x (p+j.val)

variable {t : ℕ}

def tiny (i : Mark t) (s : Bool) := startL i + (if s then 94 else 0)

def bit (x : Bits (L t)) : Cut t → Bool
  | .inl i => get x i.val
  | .inr (.inl (i,j)) => mainLayer.word (part x (startF i) G) j
  | .inr (.inr (.inl (i,s,j))) =>
      Layer.special s (get x i.val) (part x (tiny i s) 94) j
  | .inr (.inr (.inr (i,j))) => mainLayer.word (part x (startA i) G) j

lemma block {a k n d : ℕ} (hl : a ≤ k) (hu : k < a+d*n) (hd : 0 < d) :
    ∃ (i : Fin n) (j : Fin d), k = a + d*i.val + j.val := by
  have hi : (k-a)/d < n := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨⟨_,hi⟩, ⟨_,Nat.mod_lt (k-a) hd⟩, ?_⟩
  have h := Nat.div_add_mod (k-a) d
  dsimp only
  omega

lemma locate (k : ℕ) (hk : k < L t) :
    (∃ i : Mark t, k = i.val) ∨
    (∃ (i : Front t) (j : Fin G), k = startF i + j.val) ∨
    (∃ (i : Mark t) (s : Bool) (j : Fin 94), k = tiny i s + j.val) ∨
    (∃ (i : After t) (j : Fin G), k = startA i + j.val) := by
  by_cases h : k < M t
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  right
  by_cases h' : k < 16812*M t
  · left
    exact block (le_of_not_gt h) (by unfold F M G; unfold M G at h'; omega)
      (by decide : 0 < G)
  right
  by_cases h'' : k < 17000*M t
  · left
    obtain ⟨i,j,hj⟩ := block (n:=M t) (le_of_not_gt h') (by omega) (by decide : 0 < 188)
    by_cases hj' : j.val < 94
    · exact ⟨i,false,⟨j,hj'⟩,by simp [tiny,startL,hj]⟩
    · refine ⟨i,true,⟨j.val-94,by omega⟩,?_⟩
      simp only [tiny,startL,ite_true]
      omega
  · right
    exact block (le_of_not_gt h'') (by unfold A M G; unfold L M G at hk; omega)
      (by decide : 0 < G)

/-- All completed decisions determine the corresponding input bits. -/
lemma recover_prefix {x y : Bits (L t)} {a : ℕ}
    (h : ∀ d : Cut t, start d < a → bit x d = bit y d)
    (k : Fin (L t)) (hk : k.val < a) : x k = y k := by
  suffices hh : get x k.val = get y k.val by simpa [get] using hh
  rcases locate k.val k.isLt with ⟨i,hi⟩ | ⟨i,j,hj⟩ | ⟨i,s,j,hj⟩ | ⟨i,j,hj⟩
  · rw [hi]
    exact h (early i) (show i.val < a by omega)
  · have hh : mainLayer.word (part x (startF i) G) = mainLayer.word (part y (startF i) G) :=
      funext (fun z => h (front i z) (show startF i < a by omega))
    rw [hj]
    exact congrFun (mainLayer.inj hh) j
  · have hl : startL i < a := by unfold tiny at hj; omega
    have he : get x i.val = get y i.val :=
      h (early i) (show i.val < a by unfold startL at hl; omega)
    have hh : Layer.special s (get x i.val) (part x (tiny i s) 94) =
        Layer.special s (get y i.val) (part y (tiny i s) 94) :=
      funext (fun z => h (late i s z) hl)
    rw [he] at hh
    rw [hj]
    exact congrFun (Layer.special_inj s _ hh) j
  · have hh : mainLayer.word (part x (startA i) G) = mainLayer.word (part y (startA i) G) :=
      funext (fun z => h (after i z) (show startA i < a by omega))
    rw [hj]
    exact congrFun (mainLayer.inj hh) j

theorem bit_inj : Function.Injective (@bit t) := by
  intro x y he
  exact funext (fun k => recover_prefix (a:=L t) (fun d _ => congrFun he d) k k.isLt)

def tree (t : ℕ) : Code (Bits (L t)) (Cut t) :=
  ⟨bit,clock,angle,bit_inj,clock_inj,angle_inj⟩

def messages (t : ℕ) : (tree t).Messages price where
  send d y := part y (start d) (price d)
  decode := by
    intro b x y z d hy hz he
    funext k
    by_cases hk : k.val < start d
    · exact recover_prefix (a:=start d) (fun e h => (hy.2.2 _ (earlier h)).symm.trans
        (hz.2.2 _ (earlier h))) k hk
    · have hlt : k.val - start d < price d := by unfold price; omega
      have hh := congrFun he ⟨_,hlt⟩
      simpa [part, Nat.add_sub_of_le (le_of_not_gt hk),get] using hh

end
end LowerHalf.Calendar
