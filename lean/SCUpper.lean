import SCGain
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The dyadic bound at level j includes a single final budget of N/m² pairs. -/
def Level (R : Finset G) (m j : ℕ) : Prop :=
  ∀ U : Finset G, U ⊆ R ∩ D univ → 2^j * U.card ≤ Fintype.card G →
    ∃ F : Finset (Finset G), Serves R U F ∧
      2^j * m^2 * F.card ≤ 4*(j+2)*Fintype.card G + 2^j*Fintype.card G

theorem last_level (R : Finset G) {m : ℕ} (hm : 4 ≤ m) : Level R m m := by
  intro U hU hu
  obtain ⟨F,hF,hf⟩ := pair_cover U (Subset.trans hU inter_subset_right)
  refine ⟨F,?_,?_⟩
  · unfold Serves
    rw [hF]
    exact ⟨Subset.refl _,Subset.trans hU inter_subset_left⟩
  calc
    _ ≤ 2^m * 2^m * U.card := Nat.mul_le_mul (Nat.mul_le_mul_left _ (sq_le_exp hm)) hf
    _ = 2^m * (2^m * U.card) := mul_assoc _ _ _
    _ ≤ 2^m * Fintype.card G := Nat.mul_le_mul_left _ hu
    _ ≤ _ := Nat.le_add_left _ _

/-- A gain pays for one additional clique at the current level. -/
theorem charge {m j a u v f g n : ℕ}
    (gain' : m^2 ≤ 2*(j+1)*a) (split : v+a=u) (size : g ≤ f+1)
    (budget : 2^(j+1)*m^2*f ≤ 4*(j+1)*2^j*v + 4*(j+3)*n + 2^(j+1)*n) :
    2^(j+1)*m^2*g ≤ 4*(j+1)*2^j*u + 4*(j+3)*n + 2^(j+1)*n := by
  have p := Nat.mul_le_mul_left (2^(j+1)) gain'
  refine (Nat.mul_le_mul_left _ size).trans ?_
  rw [← split]
  rw [pow_succ 2 j] at budget p ⊢
  nlinarith only [budget,p]

theorem intermediate {R : Finset G} {m j : ℕ} (hm : 4 ≤ m)
    (lo : (2^m)^128 ≤ Fintype.card G) (hi : Fintype.card G ≤ (2^m)^160)
    (hr : Dense R m) (hj : j < m) (tail : Level R m (j+1))
    (U : Finset G) (hU : U ⊆ R ∩ D univ) :
    ∃ F : Finset (Finset G), Serves R U F ∧
      2^(j+1)*m^2*F.card ≤ 4*(j+1)*2^j*U.card + 4*(j+3)*Fintype.card G +
        2^(j+1)*Fintype.card G := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : 2^(j+1)*U.card ≤ Fintype.card G
    · obtain ⟨F,hF,hf⟩ := tail U hU h
      refine ⟨F,hF,?_⟩
      exact hf.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    obtain ⟨A,hA,hg⟩ := gain hm lo hi hr (Subset.trans hU inter_subset_left)
      (Nat.succ_pos j) hj (le_of_not_ge h)
    have hpos : 0 < (U ∩ D A).card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hg
      have hm' : 0 < m := by omega
      exact (Nat.not_le_of_lt (by positivity : 0 < m^2)) hg
    have hs : U \ D A ⊂ U := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset,?_⟩
      intro he
      have he' := card_sdiff_add_card_inter U (D A)
      rw [he] at he'
      omega
    obtain ⟨F,hF,hf⟩ := ih _ hs (Subset.trans sdiff_subset hU)
    exact ⟨insert A F,extend_cover hF hA,charge hg (card_sdiff_add_card_inter U (D A))
      (card_insert_le A F) hf⟩

theorem earlier_level {R : Finset G} {m j : ℕ} (hm : 4 ≤ m)
    (lo : (2^m)^128 ≤ Fintype.card G) (hi : Fintype.card G ≤ (2^m)^160)
    (hr : Dense R m) (hj : j < m) (tail : Level R m (j+1)) :
    Level R m j := by
  intro U hU hu
  obtain ⟨F,hF,hf⟩ := intermediate hm lo hi hr hj tail U hU
  refine ⟨F,hF,?_⟩
  have hx := Nat.mul_le_mul_left (4*(j+1)) hu
  rw [pow_succ 2 j] at hf
  nlinarith only [hf,hx]

/-- Upper bound with no logarithmic loss. -/
theorem cover_upper {R : Finset G} {m : ℕ} (hm : 4 ≤ m)
    (lo : (2^m)^128 ≤ Fintype.card G) (hi : Fintype.card G ≤ (2^m)^160)
    (hr : Dense R m) :
    ∃ F : Finset (Finset G), F.biUnion D = R ∩ D univ ∧ m^2 * F.card ≤ 9 * Fintype.card G := by
  have h : Level R m 0 := Nat.decreasingInduction' (P := Level R m)
    (fun _ hj _ h => earlier_level hm lo hi hr hj h) (Nat.zero_le _) (last_level R hm)
  obtain ⟨F,hF,hf⟩ := h (R ∩ D univ) (Subset.refl _) (by rw [pow_zero, one_mul]; exact card_le_univ _)
  refine ⟨F,Subset.antisymm (subset_inter hF.2 ?_) hF.1,?_⟩
  · intro x hx
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp hx
    exact D_mono (subset_univ _) ha
  · rw [pow_zero, one_mul, one_mul] at hf
    omega

end SumCover
