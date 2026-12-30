import SCChoice
import SCClique
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A single choice handles a prescribed fraction of the logarithmic target
even when the remaining colours themselves give a bipartite graph. -/
theorem gain {R U : Finset G} {m j : ℕ}
    (hm : 4 ≤ m) (lo : (2^m)^128 ≤ Fintype.card G) (hi : Fintype.card G ≤ (2^m)^160)
    (hr : Dense R m) (hu : U ⊆ R) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hsize : Fintype.card G ≤ 2^j * U.card) :
    ∃ A : Finset G, D A ⊆ R ∧ m^2 ≤ 2*j*(U ∩ D A).card := by
  let s := m/j
  have hs : 1 ≤ s := Nat.div_pos hjm hj
  have hs' : s ≤ m := Nat.div_le_self _ _
  have hp : j*s ≤ m := Nat.mul_div_le _ _
  obtain ⟨X,hX,hall⟩ := choice U hm hs hp hi hsize
  obtain ⟨B,hBX,_,hB,hDB,_⟩ :=
    clique (B := ∅) hm lo hr (by simp) hs' X hX
  have hb : B.card ≤ m := hB.le.trans hs'
  obtain ⟨C,hCY,hBC,hC,hDC,hcross⟩ :=
    clique hm lo hr hb (le_refl m) (neigh U B) (hall B hBX hB)
  have hc : cross B C ⊆ U := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_cross.mp hz
    exact (mem_filter.mp (hCY hy)).2 x hx
  refine ⟨B ∪ C, D_union_sub hDB hDC (Subset.trans hc hu), ?_⟩
  have hh' : (cross B C).card ≤ (U ∩ D (B ∪ C)).card :=
    card_le_card (subset_inter hc (cross_sub hBC))
  rw [hcross, hB] at hh'
  have h₁ : m < j * (s+1) := Nat.lt_mul_div_succ m hj
  have h₂ : j * (s+1) ≤ j * (2*s) := Nat.mul_le_mul_left j (by omega)
  calc
    m^2 = m * m := sq _
    _ ≤ j * (2*s) * m := Nat.mul_le_mul_right _ (h₁.le.trans h₂)
    _ = 2*j*(s*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh'

/-- A partial cover can overlap colours chosen earlier, but it cannot leave R. -/
def Serves (R U : Finset G) (F : Finset (Finset G)) : Prop :=
  U ⊆ F.biUnion D ∧ F.biUnion D ⊆ R

omit [Fintype G] in
theorem extend_cover {R U A : Finset G} {F : Finset (Finset G)}
    (h : Serves R (U \ D A) F) (ha : D A ⊆ R) : Serves R U (insert A F) := by
  unfold Serves
  rw [biUnion_insert]
  refine ⟨?_, union_subset ha h.2⟩
  intro x hx
  by_cases h₁ : x ∈ D A
  · exact mem_union_left _ h₁
  exact mem_union_right _ (h.1 (mem_sdiff.mpr ⟨hx,h₁⟩))

/-- Every subset of the attainable colours has a cover by pairs. -/
theorem pair_cover (U : Finset G) (hU : U ⊆ D univ) :
    ∃ F : Finset (Finset G), F.biUnion D = U ∧ F.card ≤ U.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert z U hz ih =>
    have su : U ⊆ D (univ : Finset G) := Subset.trans (subset_insert z U) hU
    obtain ⟨F,hF,hk⟩ := ih su
    obtain ⟨x,_,y,_,hne,rfl⟩ := mem_D.mp (hU (mem_insert_self _ _))
    refine ⟨insert {x,y} F,?_,?_⟩
    · rw [biUnion_insert, D_pair hne, hF, singleton_union]
    · rw [card_insert_of_notMem hz]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hk 1)

end SumCover
