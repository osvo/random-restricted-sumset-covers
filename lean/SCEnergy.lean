import SCBasic

noncomputable section
open Finset
open scoped Classical

namespace SumCover

variable {G : Type*} [DecidableEq G]

private def sign (R : Finset G) (x : G) : ℤ :=
  if x ∈ R then 1 else -1

private lemma sign_sq (R : Finset G) (x : G) : sign R x ^ 2 = 1 := by
  unfold sign
  split_ifs <;> norm_num

private lemma sign_insert_self (a : G) (s : Finset G) : sign (insert a s) a = 1 := by
  simp [sign]

private lemma sign_not_mem (a : G) (s : Finset G) (ha : a ∉ s) : sign s a = -1 := by
  simp [sign, ha]

private lemma sign_insert_other (a b : G) (s : Finset G) (hab : b ≠ a) :
    sign (insert a s) b = sign s b := by
  simp [sign, hab]

private lemma sum_sign_unique (s : Finset G) (a : G) (ha : a ∈ s)
    (f : Finset G → ℤ)
    (hf : ∀ t ⊆ s.erase a, f (insert a t) = f t) :
    ∑ R ∈ s.powerset, sign R a * f R = 0 := by
  have ha' : a ∉ s.erase a := by simp
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert ha']
  have hleft :
      (∑ t ∈ (s.erase a).powerset, sign t a * f t) =
        -(∑ t ∈ (s.erase a).powerset, f t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hta : a ∉ t := fun hat => ha' ((Finset.mem_powerset.mp ht) hat)
    simp [sign_not_mem a t hta]
  have hright :
      (∑ t ∈ (s.erase a).powerset, sign (insert a t) a * f (insert a t)) =
        (∑ t ∈ (s.erase a).powerset, f t) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [sign_insert_self, hf t (Finset.mem_powerset.mp ht)]
  rw [hleft, hright]
  ring

variable [Fintype G]

private lemma sum_sign_pair_zero (a b : G) (hab : a ≠ b) :
    (∑ R : Finset G, sign R a * sign R b) = 0 := by
  rw [← Finset.powerset_univ]
  exact sum_sign_unique (Finset.univ : Finset G) a (Finset.mem_univ a)
    (fun R => sign R b) (by
      intro t ht
      exact sign_insert_other a b t (Ne.symm hab))

private lemma sum_sign_four_zero (a b c d : G) (hab : a ≠ b) (hcd : c ≠ d)
    (hp : ({a, b} : Finset G) ≠ {c, d}) :
    (∑ R : Finset G, sign R a * sign R b * sign R c * sign R d) = 0 := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := by
      intro h
      apply hp
      simp [h]
    calc
      _ = ∑ R : Finset G, sign R b * sign R d := by
        apply Finset.sum_congr rfl
        intro R _
        rw [show sign R a * sign R b * sign R a * sign R d =
          sign R a ^ 2 * (sign R b * sign R d) by ring, sign_sq]
        ring
      _ = 0 := sum_sign_pair_zero b d hbd
  · by_cases had : a = d
    · subst d
      have hbc : b ≠ c := by
        intro h
        apply hp
        simpa [h] using (Finset.insert_comm a c (∅ : Finset G))
      calc
        _ = ∑ R : Finset G, sign R b * sign R c := by
          apply Finset.sum_congr rfl
          intro R _
          rw [show sign R a * sign R b * sign R c * sign R a =
            sign R a ^ 2 * (sign R b * sign R c) by ring, sign_sq]
          ring
        _ = 0 := sum_sign_pair_zero b c hbc
    · rw [← Finset.powerset_univ]
      have h := sum_sign_unique (Finset.univ : Finset G) a (Finset.mem_univ a)
        (fun R => sign R b * sign R c * sign R d) (by
          intro t ht
          simp only [sign_insert_other a b t (Ne.symm hab),
            sign_insert_other a c t (Ne.symm hac),
            sign_insert_other a d t (Ne.symm had)])
      simpa only [mul_assoc] using h

variable [AddCommGroup G]

private def corr (R : Finset G) (x z : G) : ℤ :=
  ∑ y ∈ (Finset.univ : Finset G), sign R (x + y) * sign R (z + y)

private def energy (R : Finset G) : ℤ :=
  ∑ x ∈ (Finset.univ : Finset G),
    ∑ z ∈ (Finset.univ : Finset G), corr R x z ^ 2

private lemma corr_sq_expand (R : Finset G) (x z : G) :
    corr R x z ^ 2 =
      ∑ y ∈ (Finset.univ : Finset G),
        ∑ w ∈ (Finset.univ : Finset G),
          sign R (x+y) * sign R (z+y) * sign R (x+w) * sign R (z+w) := by
  unfold corr
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro w _
  ring

omit [Fintype G] [AddCommGroup G] in
private lemma four_le_one (R : Finset G) (a b c d : G) :
    sign R a * sign R b * sign R c * sign R d ≤ 1 := by
  unfold sign
  split_ifs <;> norm_num

private lemma sum_four_le (x z y w : G) (hxz : x ≠ z) :
    (∑ R : Finset G,
       sign R (x+y) * sign R (z+y) * sign R (x+w) * sign R (z+w)) ≤
       if y = w ∨ x+y = z+w then (2 : ℤ) ^ Fintype.card G else 0 := by
  by_cases hgood : y = w ∨ x+y = z+w
  · simp only [hgood, if_true]
    have hbound : (∑ R : Finset G,
      sign R (x+y) * sign R (z+y) * sign R (x+w) * sign R (z+w)) ≤
        ∑ _R : Finset G, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro R _
      exact four_le_one R _ _ _ _
    simpa using hbound
  · have hp : ({x+y, z+y} : Finset G) ≠ {x+w, z+w} := by
      intro heq
      have hmem : x+y = x+w ∨ x+y = z+w := by
        have : x+y ∈ ({x+w, z+w} : Finset G) := by rw [←heq]; simp
        simpa using this
      rcases hmem with hsame | hcross
      · exact hgood (Or.inl (add_left_cancel hsame))
      · exact hgood (Or.inr hcross)
    have hxy : x+y ≠ z+y := by
      intro h
      exact hxz (add_right_cancel h)
    have hxw : x+w ≠ z+w := by
      intro h
      exact hxz (add_right_cancel h)
    simp only [hgood, if_false]
    exact le_of_eq (sum_sign_four_zero (x+y) (z+y) (x+w) (z+w) hxy hxw hp)

omit [Fintype G] [DecidableEq G] in
private lemma cross_eq (x z y w : G) :
    x + y = z + w ↔ w = -z + (x + y) := by
  constructor
  · intro h
    calc
      w = -z + (z + w) := by abel
      _ = -z + (x + y) := by rw [h]
  · intro h
    rw [h]
    abel

private lemma sum_good_le (x z y : G) :
    (∑ w : G, if y = w ∨ x+y = z+w then (2 : ℤ)^Fintype.card G else 0)
      ≤ 2 * (2 : ℤ)^Fintype.card G := by
  let C : ℤ := (2 : ℤ)^Fintype.card G
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ w : G, ((if y = w then C else 0) +
          (if x+y = z+w then C else 0)) := by
      apply Finset.sum_le_sum
      intro w _
      by_cases h₁ : y = w <;> by_cases h₂ : x+y = z+w <;>
        simp [h₁, h₂, C] <;> omega
    _ = (∑ w : G, if y = w then C else 0) +
          (∑ w : G, if x+y = z+w then C else 0) := by
      rw [Finset.sum_add_distrib]
    _ = C + C := by
      have hc : (∑ w : G, if x+y = z+w then C else 0) = C := by
        simp only [cross_eq]
        simp
      simp [hc]
    _ = 2 * (2 : ℤ)^Fintype.card G := by ring

private lemma corr_sq_mean_le (x z : G) (hxz : x ≠ z) :
    (∑ R : Finset G, corr R x z ^ 2) ≤
      2 * (Fintype.card G : ℤ) * (2 : ℤ)^Fintype.card G := by
  calc
    _ = ∑ y : G, ∑ w : G, ∑ R : Finset G,
          sign R (x+y) * sign R (z+y) * sign R (x+w) * sign R (z+w) := by
      simp_rw [corr_sq_expand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ ≤ ∑ y : G, ∑ w : G,
          if y = w ∨ x+y = z+w then (2 : ℤ)^Fintype.card G else 0 := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro w _
      exact sum_four_le x z y w hxz
    _ ≤ ∑ _y : G, 2 * (2 : ℤ)^Fintype.card G := by
      apply Finset.sum_le_sum
      intro y _
      exact sum_good_le x z y
    _ = 2 * (Fintype.card G : ℤ) * (2 : ℤ)^Fintype.card G := by
      simp [mul_assoc, mul_comm]

private lemma corr_self (R : Finset G) (x : G) :
    corr R x x = (Fintype.card G : ℤ) := by
  unfold corr
  simp_rw [← pow_two, sign_sq]
  simp

private lemma corr_sq_mean_self (x : G) :
    (∑ R : Finset G, corr R x x ^ 2) =
      (Fintype.card G : ℤ)^2 * (2 : ℤ)^Fintype.card G := by
  simp [corr_self, mul_comm]

private lemma energy_mean_le :
    (∑ R : Finset G, energy R) ≤
      3 * (Fintype.card G : ℤ)^3 * (2 : ℤ)^Fintype.card G := by
  let N : ℤ := Fintype.card G
  let P : ℤ := (2 : ℤ)^Fintype.card G
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  calc
    _ = ∑ x : G, ∑ z : G, ∑ R : Finset G, corr R x z ^ 2 := by
      unfold energy
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ ≤ ∑ _x : G, (N^2 * P + N * (2*N*P)) := by
      apply Finset.sum_le_sum
      intro x _
      calc
        _ = (∑ z ∈ (Finset.univ : Finset G).erase x,
              ∑ R : Finset G, corr R x z ^ 2) +
              (∑ R : Finset G, corr R x x ^ 2) := by
            exact (Finset.sum_erase_add _ _ (Finset.mem_univ x)).symm
        _ ≤ (∑ _z ∈ (Finset.univ : Finset G).erase x, 2*N*P) + N^2*P := by
            apply add_le_add
            · apply Finset.sum_le_sum
              intro z hz
              have hxz : x ≠ z := (Finset.mem_erase.mp hz).1.symm
              simpa [N, P] using corr_sq_mean_le x z hxz
            · exact le_of_eq (by simpa [N,P] using corr_sq_mean_self x)
        _ ≤ N * (2*N*P) + N^2*P := by
            have hcard : (((Finset.univ : Finset G).erase x).card : ℤ) ≤ N := by
              change (((Finset.univ : Finset G).erase x).card : ℤ) ≤
                (Fintype.card G : ℤ)
              exact_mod_cast (Finset.card_erase_le :
                ((Finset.univ : Finset G).erase x).card ≤ (Finset.univ : Finset G).card)
            simp only [Finset.sum_const, nsmul_eq_mul]
            nlinarith [mul_nonneg (show 0 ≤ 2*N*P by positivity)
              (show 0 ≤ N - (((Finset.univ : Finset G).erase x).card : ℤ) by omega)]
        _ = N^2*P + N*(2*N*P) := by ring
    _ = N*(N^2 * P + N * (2*N*P)) := by simp [N]
    _ = 3 * (Fintype.card G : ℤ)^3 * (2 : ℤ)^Fintype.card G := by
      dsimp [N,P]
      ring

private def balance (R W : Finset G) (y : G) : ℤ :=
  ∑ x ∈ W, sign R (x+y)

omit [Fintype G] in
private lemma balance_eq (R W : Finset G) (y : G) :
    balance R W y =
      2 * ((W.filter fun x => x+y ∈ R).card : ℤ) - (W.card : ℤ) := by
  induction W using Finset.induction_on with
  | empty => simp [balance]
  | @insert x W hx ih =>
      by_cases hxy : x+y ∈ R
      · calc
          balance R (insert x W) y = sign R (x+y) + balance R W y := by
            simp [balance, hx]
          _ = 1 + (2 * ((W.filter fun z => z+y ∈ R).card : ℤ) - W.card) := by
            rw [ih]
            simp [sign, hxy]
          _ = 2 * (((insert x W).filter fun z => z+y ∈ R).card : ℤ) -
                ((insert x W).card : ℤ) := by
            simp [hx, hxy, Finset.filter_insert]
            ring
      · calc
          balance R (insert x W) y = sign R (x+y) + balance R W y := by
            simp [balance, hx]
          _ = -1 + (2 * ((W.filter fun z => z+y ∈ R).card : ℤ) - W.card) := by
            rw [ih]
            simp [sign, hxy]
          _ = 2 * (((insert x W).filter fun z => z+y ∈ R).card : ℤ) -
                ((insert x W).card : ℤ) := by
            simp [hx, hxy, Finset.filter_insert]
            ring

omit [Fintype G] in
private lemma balance_square_large (R W : Finset G) (y : G)
    (hsmall : 4 * (W.filter fun x => y+x ∈ R).card < W.card) :
    (W.card : ℤ)^2 ≤ 4 * balance R W y ^ 2 := by
  have hfilter : (W.filter fun x => y+x ∈ R) =
      (W.filter fun x => x+y ∈ R) := by
    ext x
    simp [add_comm y]
  rw [hfilter] at hsmall
  have hb := balance_eq R W y
  have hs : 2 * balance R W y ≤ -(W.card : ℤ) := by
    omega
  have hpos : 0 ≤ (W.card : ℤ) := by positivity
  have h₁ : 0 ≤ -2 * balance R W y - W.card := by omega
  have h₂ : 0 ≤ -2 * balance R W y + W.card := by omega
  nlinarith [mul_nonneg h₁ h₂]

private lemma balance_mass_large (R W : Finset G)
    (hsmall : ∀ y ∈ W, 4 * (W.filter fun x => y+x ∈ R).card < W.card) :
    (W.card : ℤ)^3 ≤ 4 * ∑ y : G, balance R W y ^ 2 := by
  calc
    (W.card : ℤ)^3 = ∑ _y ∈ W, (W.card : ℤ)^2 := by
      simp [pow_succ, mul_assoc]
    _ ≤ ∑ y ∈ W, 4 * balance R W y ^ 2 := by
      apply Finset.sum_le_sum
      intro y hy
      exact balance_square_large R W y (hsmall y hy)
    _ = 4 * ∑ y ∈ W, balance R W y ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ 4 * ∑ y : G, balance R W y ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
        (f := fun y => balance R W y ^ 2) (by intro y _ _; positivity)
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

private lemma balance_mass_eq_corr (R W : Finset G) :
    (∑ y : G, balance R W y ^ 2) =
      ∑ x ∈ W, ∑ z ∈ W, corr R x z := by
  calc
    _ = ∑ y : G, ∑ x ∈ W, ∑ z ∈ W,
          sign R (x+y) * sign R (z+y) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold balance
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ x ∈ W, ∑ z ∈ W,
          ∑ y : G, sign R (x+y) * sign R (z+y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x ∈ W, ∑ z ∈ W, corr R x z := rfl

private lemma corr_mass_sq_le_energy (R W : Finset G) :
    (∑ x ∈ W, ∑ z ∈ W, corr R x z)^2 ≤
      (W.card : ℤ)^2 * energy R := by
  have hcs := (sq_sum_le_card_mul_sum_sq
    (s := W.product W) (f := fun p : G × G => corr R p.1 p.2))
  have hsubset : W.product W ⊆
      (Finset.univ : Finset G).product (Finset.univ : Finset G) := by
    intro p hp
    simp
  have hsum : (∑ p ∈ W.product W, corr R p.1 p.2 ^ 2) ≤ energy R := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (f := fun p : G × G => corr R p.1 p.2 ^ 2)
      (by intro p _ _; positivity)
    calc
      _ ≤ ∑ p ∈ (Finset.univ : Finset G).product (Finset.univ : Finset G),
            corr R p.1 p.2 ^ 2 := h
      _ = energy R := (Finset.sum_product _ _
        (fun p : G × G => corr R p.1 p.2 ^ 2)).trans rfl
  have hcs' : (∑ x ∈ W, ∑ z ∈ W, corr R x z)^2 ≤
      (W.card : ℤ)^2 * (∑ x ∈ W, ∑ z ∈ W, corr R x z ^ 2) := by
    have h₁ : (∑ p ∈ W.product W, corr R p.1 p.2) =
        ∑ x ∈ W, ∑ z ∈ W, corr R x z :=
      Finset.sum_product W W (fun p : G × G => corr R p.1 p.2)
    have h₂ : (∑ p ∈ W.product W, corr R p.1 p.2 ^ 2) =
        ∑ x ∈ W, ∑ z ∈ W, corr R x z ^ 2 :=
      Finset.sum_product W W (fun p : G × G => corr R p.1 p.2 ^ 2)
    have hc : (W.product W).card = W.card * W.card :=
      Finset.card_product W W
    rw [h₁, h₂, hc] at hcs
    simpa only [Nat.cast_mul, pow_two] using hcs
  have hsum' : (∑ x ∈ W, ∑ z ∈ W, corr R x z ^ 2) ≤ energy R := by
    calc
      _ = ∑ p ∈ W.product W, corr R p.1 p.2 ^ 2 :=
        (Finset.sum_product W W (fun p : G × G => corr R p.1 p.2 ^ 2)).symm
      _ ≤ energy R := hsum
  calc
    _ ≤ (W.card : ℤ)^2 * (∑ x ∈ W, ∑ z ∈ W, corr R x z ^ 2) := hcs'
    _ ≤ (W.card : ℤ)^2 * energy R :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)

private lemma energy_large_of_sparse (R W : Finset G)
    (hw : 0 < W.card)
    (hsmall : ∀ y ∈ W, 4 * (W.filter fun x => y+x ∈ R).card < W.card) :
    (W.card : ℤ)^4 ≤ 16 * energy R := by
  let B : ℤ := ∑ x ∈ W, ∑ z ∈ W, corr R x z
  have hmass : (W.card : ℤ)^3 ≤ 4 * B := by
    simpa [B, balance_mass_eq_corr] using balance_mass_large R W hsmall
  have hcs : B^2 ≤ (W.card : ℤ)^2 * energy R := by
    exact corr_mass_sq_le_energy R W
  have hW : 0 < (W.card : ℤ) := by exact_mod_cast hw
  have hB : 0 ≤ B := by nlinarith
  have hsq : (W.card : ℤ)^6 ≤ 16 * B^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 4*B - (W.card : ℤ)^3 by omega)
      (show 0 ≤ 4*B + (W.card : ℤ)^3 by positivity)]
  have hprod : (W.card : ℤ)^2 * (W.card : ℤ)^4 ≤
      (W.card : ℤ)^2 * (16 * energy R) := by
    nlinarith [hcs]
  exact le_of_mul_le_mul_left hprod (pow_pos hW 2)

private lemma energy_large_of_not_dense (R : Finset G) (m : ℕ) (hm : 4 ≤ m)
    (hbad : ¬ Dense R m) :
    (Fintype.card G : ℤ)^4 ≤ ((2 : ℕ)^m : ℤ)^96 * energy R := by
  unfold Dense at hbad
  push Not at hbad
  obtain ⟨W, hlarge, hsmall⟩ := hbad
  let Q : ℤ := ((2 : ℕ)^m : ℤ)
  let N : ℤ := Fintype.card G
  let w : ℤ := W.card
  have hNpos : 0 < Fintype.card G := Fintype.card_pos
  have hw : 0 < W.card := by
    by_contra h
    have hz : W.card = 0 := by omega
    simp [hz] at hlarge
  have hsparse : (W.card : ℤ)^4 ≤ 16 * energy R :=
    energy_large_of_sparse R W hw hsmall
  have hNw : N ≤ Q^20 * w := by
    dsimp [N,Q,w]
    exact_mod_cast hlarge
  have hQ : 16 ≤ Q := by
    dsimp [Q]
    have h := pow_le_pow_right₀ (a := (2 : ℕ)) (by norm_num) hm
    norm_num at h ⊢
    exact_mod_cast h
  have hQpos : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ16 : (16 : ℤ) ≤ Q^16 :=
    le_trans hQ (le_self_pow₀ (by omega : 1 ≤ Q) (by norm_num))
  have hE : 0 ≤ energy R := by
    unfold energy
    positivity
  have hpow : N^4 ≤ (Q^20 * w)^4 :=
    pow_le_pow_left₀ (by dsimp [N]; positivity) hNw 4
  calc
    N^4 ≤ (Q^20 * w)^4 := hpow
    _ = Q^80 * w^4 := by ring
    _ ≤ Q^80 * (16 * energy R) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [w] using hsparse
      · positivity
    _ ≤ Q^80 * (Q^16 * energy R) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_right hQ16 hE
      · positivity
    _ = Q^96 * energy R := by ring

private lemma bad_energy_big (m : ℕ) (hm : 4 ≤ m)
    (hN : ((2 : ℕ)^m)^128 ≤ Fintype.card G)
    (R : Finset G) (hbad : ¬ Dense R m) :
    (Fintype.card G : ℤ)^3 * ((2 : ℕ)^m : ℤ)^32 ≤ energy R := by
  let Q : ℤ := ((2 : ℕ)^m : ℤ)
  let N : ℤ := Fintype.card G
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hN' : Q^128 ≤ N := by
    dsimp [Q,N]
    exact_mod_cast hN
  have hbad' : N^4 ≤ Q^96 * energy R :=
    energy_large_of_not_dense R m hm hbad
  have hmul : Q^96 * (N^3 * Q^32) ≤ Q^96 * energy R := by
    calc
      _ = N^3 * Q^128 := by ring
      _ ≤ N^3 * N := by
        exact mul_le_mul_of_nonneg_left hN' (by positivity)
      _ = N^4 := by ring
      _ ≤ Q^96 * energy R := hbad'
  exact le_of_mul_le_mul_left hmul (pow_pos hQpos 96)

theorem dense_exception (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (m : ℕ) (hm : 4 ≤ m)
    (hN : ((2 : ℕ)^m)^128 ≤ Fintype.card G) :
    (2 : ℕ)^m * (univ.filter fun R : Finset G => ¬ Dense R m).card ≤
      3 * 2^(Fintype.card G) := by
  let B : Finset (Finset G) := univ.filter fun R => ¬ Dense R m
  let Q : ℤ := ((2 : ℕ)^m : ℤ)
  let N : ℤ := Fintype.card G
  let P : ℤ := (2 : ℤ)^Fintype.card G
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hB : (B.card : ℤ) * (N^3 * Q^32) ≤ 3 * N^3 * P := by
    calc
      _ = ∑ _R ∈ B, N^3 * Q^32 := by simp
      _ ≤ ∑ R ∈ B, energy R := by
        apply Finset.sum_le_sum
        intro R hR
        exact bad_energy_big m hm hN R (Finset.mem_filter.mp hR).2
      _ ≤ ∑ R : Finset G, energy R := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro R _ _
          unfold energy
          positivity
      _ ≤ 3 * N^3 * P := by simpa [N,P] using
          (energy_mean_le (G := G))
  have hB' : (B.card : ℤ) * Q^32 ≤ 3 * P := by
    have hmul : N^3 * ((B.card : ℤ) * Q^32) ≤ N^3 * (3 * P) := by
      nlinarith [hB]
    exact le_of_mul_le_mul_left hmul (pow_pos hNpos 3)
  have hQ32 : Q ≤ Q^32 := le_self_pow₀ (by omega : 1 ≤ Q) (by norm_num)
  have hfinal : Q * (B.card : ℤ) ≤ 3 * P := by
    calc
      _ ≤ Q^32 * (B.card : ℤ) := by
        exact mul_le_mul_of_nonneg_right hQ32 (by positivity)
      _ = (B.card : ℤ) * Q^32 := by ring
      _ ≤ 3 * P := hB'
  dsimp [B,Q,P] at hfinal
  exact_mod_cast hfinal

end SumCover
