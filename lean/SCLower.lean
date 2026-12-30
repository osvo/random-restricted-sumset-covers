import SCSeed
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Every restricted sumset contained in the sampled set has few colours. -/
def Small (R : Finset G) (m : ℕ) : Prop :=
  ∀ A : Finset G, D A ⊆ R → (D A).card ≤ 256*(256*m)^2

/-- Two union bounds. The lists are both fixed independently of the sampled set. -/
theorem small_exception (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (hm : 4 ≤ m) (hN : Fintype.card G ≤ (2^m)^256) :
    2^m * (univ.filter fun R : Finset G => ¬ Small R m).card ≤ 2 * 2^(Fintype.card G) := by
  let a := 256*m
  let k := 8*a
  have h₁ : 1 ≤ a := by unfold a; omega
  have h₂ : m ≤ a := by unfold a; omega
  have ha : Fintype.card G ≤ 2^a := by
    unfold a
    rw [mul_comm 256, pow_mul]
    exact hN
  let seeds := (univ : Finset G).powersetCard k
  let F := extensions (G := G) k
  let E₁ := exceptional seeds (12*a^2)
  let E₂ := exceptional F (256*a^2)
  have hcount₁ : 2^m * E₁.card ≤ 2^(Fintype.card G) := by
    apply exceptional_bound
    have hs : seeds.card ≤ (2^a)^k :=
      (fixed_card_le k).trans (Nat.pow_le_pow_left ha k)
    refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    nlinarith
  have hcount₂ : 2^m * E₂.card ≤ 2^(Fintype.card G) := by
    apply exceptional_bound
    refine (Nat.mul_le_mul_left (2^m) (extensions_le k a ha)).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold k
    nlinarith
  have sub : (univ.filter fun R : Finset G => ¬ Small R m) ⊆ E₁ ∪ E₂ := by
    intro R hR
    have hh := (mem_filter.mp hR).2
    unfold Small at hh
    push Not at hh
    obtain ⟨A,hA,hlarge⟩ := hh
    obtain ⟨B,hBA,hBr,hBk,hcase⟩ := seed A k
    rcases hcase with he|he
    · apply mem_union_left
      apply mem_biUnion.mpr
      have hsize : 12*a^2 ≤ (D B).card := by
        unfold Rich at hBr
        rw [he] at hBr
        unfold k at hBr
        nlinarith
      refine ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,hsize⟩,?_⟩
      exact mem_filter.mpr ⟨mem_univ _, Subset.trans (D_mono hBA) hA⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      have hmem : A ∈ F := mem_biUnion.mpr
        ⟨B,mem_filter.mpr ⟨mem_univ _,hBk⟩,mem_powerset.mpr he⟩
      exact ⟨A,mem_filter.mpr ⟨hmem, le_of_lt hlarge⟩,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le E₁ E₂))).trans ?_
  rw [mul_add, two_mul]
  exact Nat.add_le_add hcount₁ hcount₂

/-- Removing unattainable colours loses at most one element. -/
theorem trimmed_le (R : Finset G) : R.card ≤ (R ∩ D univ).card + 1 := by
  have h : R ⊆ insert 0 (R ∩ D univ) := by
    intro z hz
    by_cases h0 : z = 0
    · exact mem_insert.mpr (Or.inl h0)
    refine mem_insert_of_mem (mem_inter.mpr ⟨hz, mem_D.mpr ?_⟩)
    exact ⟨0,mem_univ _,z,mem_univ _,Ne.symm h0,zero_add z⟩
  exact (card_le_card h).trans (card_insert_le _ _)

theorem dense_count {R : Finset G} {m : ℕ} (h : Dense R m) : Fintype.card G ≤ 4*R.card := by
  have hn : Fintype.card G ≤ ((2:ℕ)^m)^20 * (univ : Finset G).card := by
    rw [card_univ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨x,_,hx⟩ := h univ hn
  rw [card_univ, translate_count] at hx
  exact hx

theorem cover_lower {R : Finset G} {m : ℕ} (h : Dense R m) (hs : Small R m)
    (hn : 8 ≤ Fintype.card G) (F : Finset (Finset G)) (hf : F.biUnion D = R ∩ D univ) :
    Fintype.card G ≤ 134217728 * F.card * m^2 := by
  have ht : Fintype.card G ≤ 8 * (R ∩ D univ).card := by
    have hc := dense_count h
    have hr := trimmed_le R
    omega
  have hd : ∀ A ∈ F, (D A).card ≤ 256*(256*m)^2 := by
    intro A hA
    apply hs
    intro z hz
    have hm : z ∈ F.biUnion D := mem_biUnion.mpr ⟨A,hA,hz⟩
    rw [hf] at hm
    exact (mem_inter.mp hm).1
  rw [← hf] at ht
  refine ht.trans ((Nat.mul_le_mul_left _ (card_biUnion_le_card_mul F D _ hd)).trans ?_)
  exact le_of_eq (by ring)

end SumCover
