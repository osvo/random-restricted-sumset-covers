import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Finite statements for the restricted sumset covering problem. -/
noncomputable section
open Finset
open scoped Classical
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Every sufficiently large vertex set has a vertex with many permitted neighbours.
The possible diagonal entry is harmless and will be removed before extending a clique. -/
def Dense (R : Finset G) (m : ℕ) : Prop :=
  ∀ W : Finset G, Fintype.card G ≤ ((2 : ℕ)^m)^20 * W.card →
    ∃ x ∈ W, W.card ≤ 4 * (W.filter fun y => x + y ∈ R).card

end SumCover
