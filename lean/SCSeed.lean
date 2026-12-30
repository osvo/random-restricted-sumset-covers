import SCCard
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A seed with many distinct colours, using an integral inequality. -/
def Rich (B : Finset G) : Prop := B.card ^ 2 ≤ 4 * (D B).card + B.card

/-- All extension vertices for which a strict majority of the incident colours are old. -/
def pool (B : Finset G) : Finset G :=
  univ.filter fun x => B.card < 2 * (B.filter fun b => b + x ∈ D B).card

theorem pool_le (B : Finset G) : (pool B).card ≤ 2 * (D B).card := by
  by_cases h : B.card = 0
  · have he := card_eq_zero.mp h
    have pe : pool B = ∅ := by simp [pool, he]
    rw [pe, card_empty]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  let f := fun x : G => (B.filter fun b => b + x ∈ D B).card
  calc
    B.card * (pool B).card = ∑ _x ∈ pool B, B.card := by simp [mul_comm]
    _ ≤ ∑ x ∈ pool B, 2 * f x := by
      apply sum_le_sum
      intro x hx
      exact le_of_lt (mem_filter.mp hx).2
    _ ≤ ∑ x : G, 2 * f x := sum_le_sum_of_subset (subset_univ _)
    _ = 2 * ∑ b ∈ B, (univ.filter fun x => b + x ∈ D B).card := by
      rw [← mul_sum]
      exact congrArg (2 * ·) (double_count univ B (fun x b => b + x ∈ D B))
    _ = B.card * (2 * (D B).card) := by
      simp only [translate_count, sum_const, smul_eq_mul, mul_left_comm]

omit [Fintype G] in
theorem grow {B : Finset G} (hB : Rich B) {x : G} (hx : x ∉ B)
    (h : 2 * (B.filter fun b => b + x ∈ D B).card ≤ B.card) :
    Rich (insert x B) := by
  let F := B.filter (fun b => b + x ∉ D B)
  let J := F.image (· + x)
  have hj : J.card = F.card :=
    card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have hf : B.card ≤ 2 * F.card := by
    have hp := card_filter_add_card_filter_not (s := B) (fun b => b + x ∈ D B)
    unfold F
    omega
  have dis : Disjoint (D B) J := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz'
    exact (mem_filter.mp hb).2 hz
  have sub : D B ∪ J ⊆ D (insert x B) := by
    apply union_subset (D_mono (subset_insert _ _))
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have hb' := (mem_filter.mp hb).1
    exact mem_D.mpr ⟨b,mem_insert_of_mem hb',x,mem_insert_self _ _,
      fun e => hx (e ▸ hb'), rfl⟩
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis, hj] at hh
  unfold Rich at *
  rw [card_insert_of_notMem hx]
  nlinarith

/-- Stopping at the size cap is the only alternative to a deterministic list of extensions. -/
theorem seed (A : Finset G) (k : ℕ) :
    ∃ B ⊆ A, Rich B ∧ B.card ≤ k ∧ (B.card = k ∨ A ⊆ B ∪ pool B) := by
  let S := A.powerset.filter (fun B => Rich B ∧ B.card ≤ k)
  have hn : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [Rich]
  obtain ⟨B,hB,hmax⟩ := exists_max_image S card hn
  obtain ⟨hb,rich,le⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hb
  refine ⟨B,sub,rich,le,?_⟩
  by_cases e : B.card = k
  · exact Or.inl e
  right
  intro x hx
  by_cases xb : x ∈ B
  · exact mem_union_left _ xb
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨mem_univ x,?_⟩
  by_contra! h
  have good : insert x B ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hx sub), grow rich xb h, ?_⟩
    rw [card_insert_of_notMem xb]
    omega
  have := hmax _ good
  rw [card_insert_of_notMem xb] at this
  omega

def extensions (k : ℕ) : Finset (Finset G) :=
  (univ.filter fun B : Finset G => B.card ≤ k).biUnion fun B => (B ∪ pool B).powerset

theorem extensions_le (k a : ℕ) (ha : Fintype.card G ≤ 2^a) :
    (extensions (G := G) k).card ≤ 2^((a+1)*k + 3*k^2) := by
  rw [pow_add]
  let S := univ.filter fun B : Finset G => B.card ≤ k
  have h : ∀ B ∈ S, (B ∪ pool B).powerset.card ≤ 2^(3*k^2) := by
    intro B hB
    have hbk : B.card ≤ k := (mem_filter.mp hB).2
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    have q := card_union_le B (pool B)
    have w := pool_le B
    have u := D_bound B
    have hk := Nat.pow_le_pow_left hbk 2
    have hb : B.card ≤ B.card ^ 2 := Nat.le_self_pow (by decide) _
    omega
  refine (card_biUnion_le_card_mul S _ _ h).trans ?_
  exact Nat.mul_le_mul_right _ (all_small_le k a ha)

end SumCover
