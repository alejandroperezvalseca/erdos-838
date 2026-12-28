import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-! Binary cuts and planar convexity for Erdős problem 838. -/

namespace LowerHalf

abbrev Point := ℝ × ℝ

/-- All members are vertices. The empty set is included. -/
def Extreme (S : Set Point) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p})

/-- The slope of the chord. Only used between points with distinct abscissae. -/
noncomputable def slope (p q : Point) : ℝ := (q.2-p.2)/(q.1-p.1)

def General (S : Set Point) : Prop :=
  Set.InjOn Prod.fst S ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
    p.1 < q.1 → q.1 < r.1 → slope p q ≠ slope q r

end LowerHalf
