import SCStatement
import Mathlib.Data.ZMod.Basic
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- At most half of the unconditioned samples satisfy both order bounds. -/
theorem binary_whole_bound (h : ∀ x : G, x + x = 0) :
    2 * (univ.filter fun S : Finset G => RightOrder S).card ≤ 2^(Fintype.card G) := by
  refine le_trans ?_ (half_representable h).le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro S hs
  obtain ⟨F,hF,_⟩ := (show RightOrder S from (mem_filter.mp hs).2).1
  exact mem_filter.mpr ⟨mem_univ _,⟨F,hF⟩⟩

abbrev Cube (n : ℕ) := Fin n → ZMod 2

theorem cube_order (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, ZMod.card]

theorem cube_exponent (n : ℕ) (x : Cube n) : x+x=0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul]

/-- An unbounded family violating the literal whole-group upper bound,
independently of what finite numerical upper bound is proposed. -/
theorem cube_half (n : ℕ) :
    Fintype.card (Cube n) = 2^n ∧
    2 * (univ.filter fun S : Finset (Cube n) =>
      ∃ F : Finset (Finset (Cube n)), F.biUnion D = S).card = 2^(2^n) := by
  refine ⟨cube_order n,?_⟩
  rw [half_representable (cube_exponent n), cube_order]

/-- Outside exponent two every sampling convention in the main result agrees. -/
theorem full_eq_possible (h : ∃ x : G, x + x ≠ 0) :
    badFull G = badPossible G := by
  unfold badFull badPossible
  rw [all_colours h]
  ext R
  simp [mem_filter]

/-- Failure of every finite upper bound on at least half the samples
in groups of arbitrarily large order. -/
theorem arbitrarily_large_cubes (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ Fintype.card (Cube n) ∧ ∀ k : ℕ,
      2 * (univ.filter fun S : Finset (Cube n) =>
        ∃ F : Finset (Finset (Cube n)), F.biUnion D = S ∧ F.card ≤ k).card ≤
      2^(Fintype.card (Cube n)) := by
  refine ⟨n₀,?_,?_⟩
  · rw [cube_order]
    exact Nat.lt_two_pow_self.le
  · intro k
    refine le_trans ?_ (half_representable (cube_exponent n₀)).le
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro S hS
    obtain ⟨F,hF,_⟩ := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _,⟨F,hF⟩⟩

end SumCover
