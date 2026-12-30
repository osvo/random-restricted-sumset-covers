import SCBasic

open Finset
open scoped Classical
noncomputable section

namespace SumCover
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The restricted sumset. -/
def D (A : Finset G) : Finset G :=
  (A.offDiag).image fun p => p.1 + p.2

@[simp] theorem mem_D {A : Finset G} {a : G} :
    a ∈ D A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = a := by
  simp only [D, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨x, hx, y, hy, hne, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩

theorem D_mono {A B : Finset G} (h : A ⊆ B) : D A ⊆ D B := by
  intro z hz
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_D.mp hz
  exact mem_D.mpr ⟨x,h hx,y,h hy,hne,rfl⟩

theorem D_bound (B : Finset G) : (D B).card ≤ B.card ^ 2 := by
  apply le_trans card_image_le
  have h : B.offDiag ⊆ B ×ˢ B := by
    intro z hz
    rw [mem_offDiag] at hz
    exact mem_product.mpr ⟨hz.1,hz.2.1⟩
  simpa only [card_product, sq] using card_le_card h

theorem D_pair {x y : G} (h : x ≠ y) : D {x,y} = {x+y} := by
  ext z
  rw [mem_D, mem_singleton]
  constructor
  · rintro ⟨u,hu,v,hv,huv,rfl⟩
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all [add_comm]
  · rintro rfl
    exact ⟨x,by simp,y,by simp,h,rfl⟩

/-- Colours on a complete bipartite set, with no disjointness assumed. -/
def cross (A B : Finset G) : Finset G :=
  (A ×ˢ B).image fun p => p.1 + p.2

@[simp] theorem mem_cross {A B : Finset G} {x : G} :
    x ∈ cross A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  simp only [cross, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,⟨ha,hb⟩,rfl⟩

theorem cross_insert (B C : Finset G) (y : G) :
    cross B (insert y C) = (B.image (· + y)) ∪ cross B C := by
  ext z
  simp only [mem_cross, mem_union, mem_image, mem_insert]
  constructor
  · rintro ⟨a,ha,b,(rfl|hb),rfl⟩
    · exact Or.inl ⟨a,ha,rfl⟩
    · exact Or.inr ⟨a,ha,b,hb,rfl⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩)
    · exact ⟨a,ha,y,Or.inl rfl,rfl⟩
    · exact ⟨a,ha,b,Or.inr hb,rfl⟩

theorem cross_sub {B C : Finset G} (h : Disjoint B C) : cross B C ⊆ D (B ∪ C) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_cross.mp hz
  apply mem_D.mpr
  exact ⟨x, mem_union_left _ hx, y, mem_union_right _ hy,
    fun he => disjoint_left.mp h hx (he.symm ▸ hy), rfl⟩

theorem D_union_sub {B C R : Finset G} (hB : D B ⊆ R) (hC : D C ⊆ R)
    (h : cross B C ⊆ R) : D (B ∪ C) ⊆ R := by
  intro z hz
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_D.mp hz
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hB (mem_D.mpr ⟨x,hx,y,hy,hne,rfl⟩)
  · exact h (mem_cross.mpr ⟨x,hx,y,hy,rfl⟩)
  · exact h (mem_cross.mpr ⟨y,hy,x,hx,add_comm y x⟩)
  · exact hC (mem_D.mpr ⟨x,hx,y,hy,hne,rfl⟩)

end SumCover
