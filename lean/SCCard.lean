import SCSet
import Mathlib.Data.Nat.Choose.Bounds
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem translate_count {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G) (S : Finset G) : (univ.filter fun y => x + y ∈ S).card = S.card := by
  apply card_bij (fun y _ => x + y)
  · exact fun y hy => (mem_filter.mp hy).2
  · exact fun _ _ _ _ h => add_left_cancel h
  · intro v hv
    exact ⟨v - x, mem_filter.mpr ⟨mem_univ _, by simpa using hv⟩, by simp⟩

theorem double_count {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    ∑ x ∈ A, (B.filter (P x)).card = ∑ y ∈ B, (A.filter fun x => P x y).card := by
  simp only [card_filter]
  exact sum_comm

omit [DecidableEq V] in
theorem fixed_card_le (k : ℕ) :
    ((univ : Finset V).powersetCard k).card ≤ Fintype.card V ^ k := by
  rw [card_powersetCard, card_univ]
  exact Nat.choose_le_pow _ _

theorem all_small_le [Nonempty V] (k a : ℕ) (ha : Fintype.card V ≤ 2^a) :
    (univ.filter fun B : Finset V => B.card ≤ k).card ≤ 2^((a+1)*k) := by
  have sub : (univ.filter fun B : Finset V => B.card ≤ k) ⊆
      (range (k+1)).biUnion (fun j => (univ : Finset V).powersetCard j) := by
    intro B hB
    exact mem_biUnion.mpr ⟨B.card, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hB).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  refine (card_le_card sub).trans ?_
  have h : ∀ j ∈ range (k+1), ((univ : Finset V).powersetCard j).card ≤ (2^a)^k := by
    intro j hj
    refine (fixed_card_le j).trans ?_
    exact (Nat.pow_le_pow_left ha _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hj)))
  refine (card_biUnion_le_card_mul _ _ _ h).trans ?_
  rw [card_range, add_mul a 1 k, one_mul, pow_add, pow_mul, mul_comm (k+1)]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := k))

/-- A subset containing S is specified by the part outside S. -/
def above (S : Finset V) : Finset (Finset V) := univ.filter fun R => S ⊆ R

theorem count_above (S : Finset V) :
    2^S.card * (above S).card ≤ 2^(Fintype.card V) := by
  have h : (above S).card ≤ ((univ \ S).powerset).card := by
    apply card_le_card_of_injOn (fun R => R \ S)
    · intro R _
      apply mem_powerset.mpr
      exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    · intro R hR T hT he
      have r : S ⊆ R := (mem_filter.mp hR).2
      have t : S ⊆ T := (mem_filter.mp hT).2
      change R \ S = T \ S at he
      ext x
      by_cases hx : x ∈ S
      · exact iff_of_true (r hx) (t hx)
      · have eq : x ∈ R \ S ↔ x ∈ T \ S := by rw [he]
        simpa [hx] using eq
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [card_powerset, ← pow_add, card_sdiff_of_subset (subset_univ _), card_univ,
    Nat.add_sub_of_le (card_le_univ S)]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Union bound for available sets from a fixed list with many colours. -/
def exceptional (F : Finset (Finset G)) (d : ℕ) : Finset (Finset G) :=
  (F.filter (fun A => d ≤ (D A).card)).biUnion fun A => above (D A)

theorem count_exceptional (F : Finset (Finset G)) (d : ℕ) :
    2^d * (exceptional F d).card ≤ F.card * 2^(Fintype.card G) := by
  let S := F.filter (fun A => d ≤ (D A).card)
  unfold exceptional
  refine (Nat.mul_le_mul_left (2^d) card_biUnion_le).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _A ∈ S, 2^(Fintype.card G) := by
      apply sum_le_sum
      intro A hA
      have hh : d ≤ (D A).card := (mem_filter.mp hA).2
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)).trans
        (count_above (D A))
    _ = S.card * 2^(Fintype.card G) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem exceptional_bound (F : Finset (Finset G)) (d m : ℕ) (h : 2^m * F.card ≤ 2^d) :
    2^m * (exceptional F d).card ≤ 2^(Fintype.card G) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^d)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (count_exceptional F d)).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h)

end SumCover
