import SCBinary
import SCEnergy

/-!
# Restricted sumset covers of a uniform random set

All probabilities are finite cardinality ratios. The uniform statement
quantifies over every integer accuracy parameter b, before the group.
-/
open Finset
open scoped Classical
noncomputable section
universe u
namespace SumCover

/-- Explicit failure bound for uniform samples from the whole group, projected
onto the attainable colours. -/
theorem full_failure (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 4 ≤ scale (Fintype.card G)) :
    2^scale (Fintype.card G) * (badFull G).card ≤ 5 * 2^(Fintype.card G) := by
  let n := Fintype.card G
  let m := scale n
  obtain ⟨lo,hi,_,_⟩ := scale_bounds Fintype.card_pos hm
  have hN : n ≤ (2^m)^256 :=
    hi.trans (Nat.pow_le_pow_right (by positivity) (by decide))
  let E := univ.filter fun R : Finset G => ¬ Dense R m
  let F := univ.filter fun R : Finset G => ¬ Small R m
  have sub : badFull G ⊆ E ∪ F := by
    intro R hR
    by_cases hd : Dense R m
    · by_cases hs : Small R m
      · exact False.elim ((mem_filter.mp hR).2 (bounds_of_good _ hm hd hs))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hs⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have he : 2^m * E.card ≤ 3 * 2^n := dense_exception G m hm lo
  have hf : 2^m * F.card ≤ 2 * 2^n := small_exception G m hm hN
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  exact (Nat.add_le_add he hf).trans (le_of_eq (by unfold n; ring))

/-- Explicit bound with the uniform law on subsets of D(G). -/
theorem possible_failure (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 4 ≤ scale (Fintype.card G)) :
    2^scale (Fintype.card G) * (badPossible G).card ≤ 10 * 2^(D (univ : Finset G)).card := by
  refine (Nat.mul_le_mul_left _ (possible_comparison G)).trans ((full_failure G hm).trans ?_)
  exact (Nat.mul_le_mul_left 5 (size_comparison G)).trans (le_of_eq (by ring))

/-- Uniform asymptotic assertion. For any desired reciprocal error b, one
threshold works for all finite abelian groups and for both sampling laws.
The separate theorem cube_half explains the correction to untrimmed sampling. -/
theorem uniform_random_sumsets (b : ℕ) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
        b * (badPossible G).card ≤ 2^(D (univ : Finset G)).card ∧
        b * (badFull G).card ≤ 2^(Fintype.card G) := by
  refine ⟨2^(128*(10*b+4)),?_⟩
  intro G _ _ _ hn
  have hh := scale_ge hn
  have hm : 4 ≤ scale (Fintype.card G) := by omega
  have hq := Nat.lt_two_pow_self (n := scale (Fintype.card G))
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 10*b ≤ 2^scale (Fintype.card G))).trans
      (possible_failure G hm)
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 5*b ≤ 2^scale (Fintype.card G))).trans
      (full_failure G hm)

end SumCover
