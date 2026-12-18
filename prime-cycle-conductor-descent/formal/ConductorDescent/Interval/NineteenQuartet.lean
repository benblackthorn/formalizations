module

public import ConductorDescent.Interval.NineteenArrows

/-!
# Coordinates for a row made of four pentagons

Keep the occurrence matching after completing the row. The
extra occurrence picks a distinguished block. Equal block
coordinates determine the fifth power of a product.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

/-- A completed row with the four pentagons separately indexed. -/
structure Quartet (k : ℕ) (A : G → ℂ) where
  hk : k ≠ 0
  row : IsRow k A
  /-- Unit rotation of each of the four pentagons. -/
  phase : Fin 4 → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  /-- Match each pentagon and fifth root to its occurrence in the completed row. -/
  e : (Fin 4 × ↥(roots 5)) ≃ Option G
  entry : ∀ i z, completedRow A (e (i,z)) = phase i * (z : ℂ)

omit [Group G] in
theorem Pentagons.quartet (j : Pentagons k A) (hk : k ≠ 0)
    (row : IsRow k A) (n : Fintype.card G = 19) : Nonempty (Quartet k A) := by
  obtain ⟨a,u,e,val⟩ := j.split hk n
  exact ⟨hk,row,a,u,e,val⟩

namespace Quartet

variable (V : Quartet k A)

/-- The index of the pentagon containing this occurrence. -/
@[expose]
noncomputable def site (x : Option G) : Fin 4 := (V.e.symm x).1

/-- The fifth power at each pentagon. -/
@[expose]
noncomputable def label (i : Fin 4) : ℂ := V.phase i ^ 5

omit [Group G] [Fintype G] in
theorem nz (i : Fin 4) : V.label i ≠ 0 := by
  apply pow_ne_zero
  intro eq
  have := V.unit i
  rw [eq,norm_zero] at this
  exact zero_ne_one this

omit [Group G] [Fintype G] in
theorem value (x : Option G) : completedRow A x ^ 5 = V.label (V.site x) := by
  obtain ⟨⟨i,z⟩,rfl⟩ := V.e.surjective x
  rw [V.entry,mul_pow,show (z : ℂ) ^ 5 = 1 from z.property,mul_one,site,
    Equiv.symm_apply_apply]
  rfl

omit [Group G] [Fintype G] in
theorem marked : V.label (V.site none) = 1 :=
  (V.value none).symm.trans (one_pow _)

omit [Group G] [Fintype G] in
theorem row_label (x : G) : A x ^ 5 = V.label (V.site (some x)) := V.value (some x)

omit [Fintype G] in
theorem ratio (x t : G) : (A x * star (A (x * t))) ^ 5 =
    V.label (V.site (some x)) / V.label (V.site (some (x * t))) := by
  rw [product_eq V.hk V.row, V.row_label, V.row_label]

omit [Group G] [Fintype G] in
theorem flat (eq : ∀ i, V.label i ^ s = V.label 0 ^ s) :
    IsRow (5 * s) A := by
  intro x
  change A x ^ (5 * s) = 1
  rw [pow_mul,V.row_label,eq,← eq (V.site none),V.marked,one_pow]

end Quartet

end ConductorDescent.Interval.Nineteen
