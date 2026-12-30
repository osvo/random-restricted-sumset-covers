import SCCard
import SCScale
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Common neighbourhood. Loops may occur here, since the two shores are separated later. -/
def neigh (U B : Finset G) : Finset G :=
  univ.filter fun y => ∀ b ∈ B, b + y ∈ U

def samples (W : Finset G) (t : ℕ) : Finset (Fin t → G) :=
  Fintype.piFinset (fun _ : Fin t => W)

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem samples_card (W : Finset G) (t : ℕ) : (samples W t).card = W.card^t := by
  simp [samples, Fintype.card_piFinset]

def common (U : Finset G) {t : ℕ} (f : Fin t → G) : Finset G :=
  univ.filter fun b => ∀ i, b + f i ∈ U

theorem common_sum (U : Finset G) (t : ℕ) :
    (∑ f : Fin t → G, (common U f).card) = Fintype.card G * U.card ^ t := by
  unfold common
  rw [double_count univ univ (fun (f : Fin t → G) (b : G) => ∀ i, b + f i ∈ U)]
  have step (b : G) :
      (univ.filter fun f : Fin t → G => ∀ i, b + f i ∈ U).card = U.card^t := by
    have he : (univ.filter fun f : Fin t → G => ∀ i, b + f i ∈ U) =
        samples (univ.filter fun y => b + y ∈ U) t := by
      ext f
      simp [samples, Fintype.mem_piFinset]
    rw [he, samples_card, translate_count]
  simp only [step, sum_const, card_univ, smul_eq_mul]

/-- A sample fails if its common neighbourhood contains any s-set with too few neighbours. -/
def failures (U : Finset G) (s t a : ℕ) : Finset (Fin t → G) :=
  (((univ : Finset G).powersetCard s).filter
    fun B => a * (neigh U B).card < Fintype.card G).biUnion
      (fun B => samples (neigh U B) t)

theorem few_failures (U : Finset G) (s t a : ℕ) :
    a^t * (failures U s t a).card ≤ (Fintype.card G)^s * (Fintype.card G)^t := by
  let F := ((univ : Finset G).powersetCard s).filter
    fun B => a * (neigh U B).card < Fintype.card G
  have hf : F.card ≤ (Fintype.card G)^s :=
    (card_filter_le _ _).trans (fixed_card_le _)
  unfold failures
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _B ∈ F, (Fintype.card G)^t := by
      apply sum_le_sum
      intro B hB
      rw [samples_card, ← mul_pow]
      exact Nat.pow_le_pow_left (le_of_lt (mem_filter.mp hB).2) _
    _ = F.card * (Fintype.card G)^t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hf

theorem sample_threshold (U : Finset G) {s m : ℕ}
    (hs : 1 ≤ s) (hn : Fintype.card G ≤ (2^m)^160) :
    (2^m)^16 * (failures U s (12*s) ((2^m)^16)).card ≤ (Fintype.card G)^(12*s) := by
  let a := (2:ℕ)^m
  let t := 12*s
  have hw : a^16 * (Fintype.card G)^s ≤ (a^16)^t := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn s)).trans ?_
    change a^16 * (a^160)^s ≤ (a^16)^t
    rw [← pow_mul a 160 s, ← pow_add a, ← pow_mul a 16 t]
    apply Nat.pow_le_pow_right (by unfold a; positivity)
    unfold t
    omega
  apply Nat.le_of_mul_le_mul_left _ (by unfold a; positivity : 0 < (a^16)^t)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (few_failures U s t (a^16))).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hw

/-- A first moment comparison with the small exceptional family of samples. -/
theorem good_sample (U : Finset G) (s t a : ℕ)
    (hf : a * (failures U s t a).card ≤ (Fintype.card G)^t)
    (hu : 2 * (Fintype.card G)^t < a * U.card^t) :
    ∃ f : Fin t → G, Fintype.card G ≤ a * (common U f).card ∧ f ∉ failures U s t a := by
  let E := failures U s t a
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  by_contra! h
  have step (f : Fin t → G) :
      a * (common U f).card ≤ n + (if f ∈ E then 1 else 0) * (a*n) := by
    by_cases he : f ∈ E
    · rw [if_pos he, one_mul]
      exact le_trans (Nat.mul_le_mul_left a (card_le_univ _)) (Nat.le_add_left _ _)
    · rw [if_neg he, zero_mul, add_zero]
      exact le_of_not_ge (fun hg => he (h f hg))
  have total := sum_le_sum (s := univ) (fun f _ => step f)
  rw [← mul_sum, common_sum, sum_add_distrib, sum_const, ← sum_mul, sum_boole,
      filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, Nat.cast_id] at total
  change a * (n * U.card^t) ≤ n^t*n + E.card*(a*n) at total
  have bound : E.card * (a*n) ≤ n^t * n := by
    rw [← mul_assoc, mul_comm E.card]
    exact Nat.mul_le_mul_right n hf
  have strict : 2 * n^t * n < a * U.card^t * n := Nat.mul_lt_mul_of_pos_right hu hn
  nlinarith only [total,bound,strict]

theorem choice (U : Finset G) {m s j : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s)
    (hj : j*s ≤ m) (hn : Fintype.card G ≤ (2^m)^160)
    (hu : Fintype.card G ≤ 2^j * U.card) :
    ∃ X : Finset G, Fintype.card G ≤ (2^m)^16 * X.card ∧
      ∀ B ⊆ X, B.card = s → Fintype.card G ≤ (2^m)^16 * (neigh U B).card := by
  have hq := scale_big hm
  have h0 : 0 < U.card := by
    by_contra! hz
    have he := Nat.eq_zero_of_le_zero hz
    rw [he, mul_zero] at hu
    exact (Nat.not_le_of_lt (Fintype.card_pos (α := G))) hu
  have h₁ : 2 * (Fintype.card G)^(12*s) < (2^m)^16 * U.card^(12*s) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu (12*s))) ?_
    rw [mul_pow, ← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    rw [← pow_mul, ← pow_mul]
    have h₂ : j * (12*s) = 12*(j*s) := by ring
    rw [h₂, ← pow_succ']
    apply Nat.pow_lt_pow_right (by decide)
    omega
  obtain ⟨f,hf,hout⟩ := good_sample U s (12*s) ((2^m)^16)
    (sample_threshold U hs hn) h₁
  refine ⟨common U f,hf,?_⟩
  intro B hB he
  by_contra! hb
  apply hout
  refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,hb⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro b h
  exact (mem_filter.mp (hB h)).2 i

end SumCover
