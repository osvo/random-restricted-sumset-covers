import SCCard
import SCScale
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Deleting these points prevents repetitions between columns of B + C. -/
def clashes (B : Finset G) (y : G) : Finset G :=
  insert y ((B ×ˢ B).image fun p => (p.1 + y) - p.2)

omit [Fintype G] in
theorem clashes_card (B : Finset G) (y : G) : (clashes B y).card ≤ B.card^2 + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact card_image_le.trans (by rw [card_product, sq])

omit [Fintype G] in
theorem cross_disjoint {B C : Finset G} {y : G}
    (safe : ∀ z ∈ C, z ∉ clashes B y) : Disjoint (B.image (· + y)) (cross B C) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha,z,hz,he⟩ := mem_cross.mp h
  apply safe z hz
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩, by
    change b + y - a = z
    rw [← he]
    abel⟩

omit [Fintype G] in
theorem D_extend {C R : Finset G} {y : G} (h : D C ⊆ R)
    (neigh : ∀ z ∈ C, y + z ∈ R) : D (insert y C) ⊆ R := by
  rw [← singleton_union]
  refine D_union_sub ?_ h ?_
  · intro z hz
    simp at hz
  · intro z hz
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_cross.mp hz
    rw [mem_singleton] at ha
    exact ha.symm ▸ neigh x hx

theorem clique_aux {R B : Finset G} {m : ℕ} (hm : 4 ≤ m)
    (hn : (2^m)^128 ≤ Fintype.card G) (hr : Dense R m) (hb : B.card ≤ m)
    (k : ℕ) (W : Finset G) (hw : Fintype.card G * 8^k ≤ (2^m)^20 * W.card) :
    ∃ C ⊆ W, C.card = k ∧ D C ⊆ R ∧ (cross B C).card = B.card*k := by
  induction k generalizing W with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_,?_⟩
    · intro z hz
      simp at hz
    · simp [cross]
  | succ k ih =>
    have hw' := (Nat.le_mul_of_pos_right (Fintype.card G) (by positivity : 0 < 8^(k+1))).trans hw
    obtain ⟨y,hy,hydeg⟩ := hr W hw'
    let V := (W.filter fun z => y + z ∈ R) \ clashes B y
    have big := space_large hm hn hw'
    have c : (clashes B y).card ≤ m^2 + 1 :=
      (clashes_card B y).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hb 2) 1)
    have los : (W.filter fun z => y + z ∈ R).card ≤ V.card + (clashes B y).card :=
      card_le_card_sdiff_add_card
    have hv : W.card ≤ 8 * V.card := by omega
    obtain ⟨C,hC,hk,hD,hcross⟩ := ih V (next_space hw hv)
    have mem : ∀ z ∈ C, z ∈ W ∧ y + z ∈ R ∧ z ∉ clashes B y := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hC hz)
      exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₁).2,h₂⟩
    have safe : ∀ z ∈ C, z ∉ clashes B y := fun z hz => (mem z hz).2.2
    have nmem : y ∉ C := fun h => safe _ h (mem_insert_self _ _)
    refine ⟨insert y C,insert_subset hy (fun z hz => (mem _ hz).1),?_,
      D_extend hD (fun z hz => (mem _ hz).2.1),?_⟩
    · rw [card_insert_of_notMem nmem, hk]
    · rw [cross_insert, card_union_of_disjoint (cross_disjoint safe),
          card_image_of_injective _ (fun _ _ e => add_right_cancel e), hcross]
      ring

/-- Find an allowed clique with no cross-colour repetitions and no vertex in B. -/
theorem clique {R B : Finset G} {m k : ℕ} (hm : 4 ≤ m)
    (hn : (2^m)^128 ≤ Fintype.card G) (hr : Dense R m) (hb : B.card ≤ m)
    (hk : k ≤ m) (W : Finset G) (hw : Fintype.card G ≤ (2^m)^16 * W.card) :
    ∃ C ⊆ W, Disjoint B C ∧ C.card = k ∧ D C ⊆ R ∧ (cross B C).card = B.card*k := by
  have h₁ : W.card ≤ (W \ B).card + m :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hb _)
  have h₂ := prepare_space hm hn hk hw h₁
  obtain ⟨C,hC,hk',hd,hc⟩ := clique_aux hm hn hr hb k (W \ B) h₂
  exact ⟨C,Subset.trans hC sdiff_subset,disjoint_left.mpr (fun _ hx hy =>
    (mem_sdiff.mp (hC hy)).2 hx),hk',hd,hc⟩

end SumCover
