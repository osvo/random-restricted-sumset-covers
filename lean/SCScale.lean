import SCBasic

namespace SumCover

/-- A block of 128 binary digits gives one unit of the auxiliary scale. -/
def scale (n : ℕ) := Nat.log 2 n / 128

theorem scale_ge {n b : ℕ} (hn : 2^(128*b) ≤ n) : b ≤ scale n := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  rw [mul_comm]
  exact Nat.le_log_of_pow_le (by decide) hn

theorem scale_bounds {n : ℕ} (hn : 0 < n) (hm : 4 ≤ scale n) :
    (2^scale n)^128 ≤ n ∧ n ≤ (2^scale n)^160 ∧
      scale n ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 256*scale n := by
  have a := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  unfold scale at *
  rw [← pow_mul, ← pow_mul]
  exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans a,
    b.le.trans (Nat.pow_le_pow_right (by decide) (by omega)), by omega, by omega⟩

theorem sq_le_exp {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem scale_big {m : ℕ} (hm : 4 ≤ m) : 16 ≤ 2^m := by
  exact Nat.pow_le_pow_right (n := 2) (by decide) hm

theorem space_large {n m w : ℕ} (hm : 4 ≤ m) (hn : (2^m)^128 ≤ n)
    (hw : n ≤ (2^m)^20 * w) : 8 * (1 + m^2) ≤ w := by
  have h₁ := scale_big hm
  have h₂ := sq_le_exp hm
  have ha : 8 * (1 + m^2) ≤ (2^m)^2 := by
    have aux : ∀ q : ℕ, 16 ≤ q → m^2 ≤ q → 8 * (1 + m^2) ≤ q^2 := by
      intro q hq h
      nlinarith
    exact aux _ h₁ h₂
  apply ha.trans
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2^m)^20)
  rw [← pow_add]
  refine le_trans ?_ (hn.trans hw)
  exact Nat.pow_le_pow_right (by positivity) (by decide)

theorem prepare_space {n m w v h : ℕ} (hm : 4 ≤ m) (hn : (2^m)^128 ≤ n)
    (hh : h ≤ m) (hw : n ≤ (2^m)^16 * w) (hv : w ≤ v + m) :
    n * 8^h ≤ (2^m)^20 * v := by
  have hq := scale_big hm
  have hbig := space_large hm hn (hw.trans
    (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by positivity) (by decide : 16 ≤ 20))))
  have hmv : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have hv' : w ≤ 2*v := by omega
  have h8 : 8^h ≤ (2^m)^3 := by
    calc
      8^h ≤ 8^m := Nat.pow_le_pow_right (by decide) hh
      _ = (2^m)^3 := by rw [← pow_mul, mul_comm m 3, pow_mul]; rfl
  calc
    _ ≤ ((2^m)^16 * (2^m * v)) * (2^m)^3 := by
      apply Nat.mul_le_mul _ h8
      exact hw.trans (Nat.mul_le_mul_left _ (hv'.trans (Nat.mul_le_mul_right _ (by omega))))
    _ = _ := by ring

theorem next_space {m n h w v : ℕ} (hw : n * 8^(h+1) ≤ (2^m)^20 * w)
    (hv : w ≤ 8*v) : n * 8^h ≤ (2^m)^20 * v := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 8)
  rw [mul_assoc, ← pow_succ]
  refine hw.trans ?_
  calc
    _ ≤ (2^m)^20 * (8*v) := Nat.mul_le_mul_left _ hv
    _ = _ := by ring

end SumCover
