import SCLower
import SCUpper
open Finset
open scoped Classical
noncomputable section
namespace SumCover

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Exact lower and upper bounds for the minimum number of summands.
Both clauses refer to covers of S itself, and the empty family is allowed. -/
def RightOrder (S : Finset G) : Prop :=
  (∃ F : Finset (Finset G), F.biUnion D = S ∧
    (Nat.log 2 (Fintype.card G))^2 * F.card ≤ 589824 * Fintype.card G) ∧
  (∀ F : Finset (Finset G), F.biUnion D = S →
    Fintype.card G ≤ 134217728 * F.card * (Nat.log 2 (Fintype.card G))^2)

/-- Bad samples, with the impossible colours removed from a whole-group sample. -/
def badFull (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  univ.filter fun R : Finset G => ¬ RightOrder (R ∩ D univ)

/-- Bad samples among the representable sets, with their natural uniform law. -/
def badPossible (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  (D (univ : Finset G)).powerset.filter fun S => ¬ RightOrder S

theorem bounds_of_good (R : Finset G) (hm : 4 ≤ scale (Fintype.card G))
    (hr : Dense R (scale (Fintype.card G))) (hs : Small R (scale (Fintype.card G))) :
    RightOrder (R ∩ D univ) := by
  let n := Fintype.card G
  let m := scale n
  obtain ⟨lo,hi,hlog,hlog'⟩ := scale_bounds Fintype.card_pos hm
  have h8 : 8 ≤ n := by
    have hh : 16 ≤ 2^m := scale_big hm
    have h₁ : 2^m ≤ (2^m)^128 := Nat.le_self_pow (by decide) _
    exact le_trans (by omega : 8 ≤ 2^m) (h₁.trans lo)
  constructor
  · obtain ⟨F,hf,hbound⟩ := cover_upper hm lo hi hr
    refine ⟨F,hf,?_⟩
    calc
      _ ≤ (256*m)^2 * F.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog' 2)
      _ = 65536 * (m^2 * F.card) := by ring
      _ ≤ 65536 * (9*n) := Nat.mul_le_mul_left _ hbound
      _ = 589824 * n := by ring
  · intro F hf
    exact (cover_lower hr hs h8 F hf).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2))

theorem possible_comparison (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (badPossible G).card ≤ (badFull G).card := by
  apply card_le_card
  intro S hS
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hS
  apply mem_filter.mpr
  rw [inter_eq_left.mpr (mem_powerset.mp h₁)]
  exact ⟨mem_univ _,h₂⟩

theorem size_comparison (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    2^(Fintype.card G) ≤ 2 * 2^(D (univ : Finset G)).card := by
  have h := trimmed_le (univ : Finset G)
  rw [card_univ,univ_inter] at h
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

/-- Pointwise representability requires exactly that no unattainable colour occur. -/
theorem representable_iff (S : Finset G) :
    (∃ F : Finset (Finset G), F.biUnion D = S) ↔ S ⊆ D univ := by
  constructor
  · rintro ⟨F,rfl⟩ z hz
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp hz
    exact D_mono (subset_univ _) ha
  · intro h
    obtain ⟨F,hF,_⟩ := pair_cover _ h
    exact ⟨F,hF⟩

theorem zero_iff : (0:G) ∈ D univ ↔ ∃ x : G, x + x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨x,_,y,_,hne,he⟩ := mem_D.mp h
    exact ⟨x, fun e => hne (add_left_cancel (e.trans he.symm))⟩
  · rintro ⟨x,hx⟩
    refine mem_D.mpr ⟨x,mem_univ _, -x,mem_univ _,?_,add_neg_cancel x⟩
    exact fun h => hx ((congrArg (x + ·) h).trans (add_neg_cancel x))

theorem all_colours (h : ∃ x : G, x + x ≠ 0) :
    D (univ : Finset G) = univ := by
  ext z
  rw [iff_true_intro (mem_univ z), iff_true]
  by_cases he : z = 0
  · rw [he]
    exact zero_iff.mpr h
  exact mem_D.mpr ⟨0,mem_univ _,z,mem_univ _,Ne.symm he,zero_add _⟩

theorem binary_colours (h : ∀ x : G, x + x = 0) :
    D (univ : Finset G) = univ.erase 0 := by
  ext z
  rw [mem_erase, and_iff_left (mem_univ z)]
  constructor
  · rintro hz rfl
    obtain ⟨x,hx⟩ := zero_iff.mp hz
    exact hx (h x)
  · intro he
    exact mem_D.mpr ⟨0,mem_univ _,z,mem_univ _,Ne.symm he,zero_add _⟩

/-- The exact exceptional proportion in exponent two, before any asymptotics. -/
theorem half_representable (h : ∀ x : G, x + x = 0) :
    2 * (univ.filter fun S : Finset G =>
      ∃ F : Finset (Finset G), F.biUnion D = S).card = 2^(Fintype.card G) := by
  have he : (univ.filter fun S : Finset G =>
      ∃ F : Finset (Finset G), F.biUnion D = S) = (D (univ : Finset G)).powerset := by
    ext S
    rw [mem_filter, mem_powerset, representable_iff, and_iff_right (mem_univ S)]
  rw [he, card_powerset, binary_colours h, ← pow_succ', card_erase_add_one (mem_univ _), card_univ]

end SumCover
