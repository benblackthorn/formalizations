module

public import ConductorDescent.Interval.NineteenPentagons
public import ConductorDescent.Interval.TimeBands
public import ConductorDescent.Statements.NineteenEdges

/-!
# Directed block pairs in the two completed rows

The two rows provide twelve ordered pairs each. Include the
identity to account for products within a block as well as
the two corrections. The resulting support is inverse closed.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open Statements.Order19 renaming Edge → Arc, edges → arcs
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}

theorem in_arcs (b : Bool) (i j : Fin 4) : (b,i,j) ∈ arcs ↔ i ≠ j := by
  simp [arcs]

theorem arc_count : arcs.card = 24 := by
  rw [arcs,card_product,offDiag_card,card_univ,card_univ]
  decide

/-- A pair of rows with their completed pentagons indexed. -/
structure Display (k : ℕ) (A B : G → ℂ) where
  pair : Pair k A B
  /-- The four indexed pentagons of the completed first row. -/
  left : Quartet k A
  /-- The four indexed pentagons of the completed second row. -/
  right : Quartet k B

omit [Group G] [Fintype G] in
theorem Quartet.valid (V : Quartet k A) (i : Fin 4) : V.label i ∈ roots k := by
  let x := V.e (i,⟨1,one_pow _⟩)
  have id : V.site x = i := by simp [x, Quartet.site]
  rw [← id, ← V.value]
  apply letter_pow
  cases x with
  | none => exact one_pow _
  | some y => exact V.row y

namespace Display

variable (H : Display k A B)

/-- The fifth-power label on a block. -/
@[expose]
noncomputable def colour (b : Bool) (i : Fin 4) : ℂ :=
  if b then H.right.label i else H.left.label i

/-- The directed ratio of fifth powers. -/
@[expose]
noncomputable def ratio (e : Arc) : ℂ :=
  H.colour e.1 e.2.1 / H.colour e.1 e.2.2

/-- The common support for all projected corrected lists. -/
@[expose]
noncomputable def support : Finset ℂ := insert 1 (arcs.image H.ratio)

theorem short : H.support.card ≤ 25 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans_eq arc_count))

theorem legal (b : Bool) (i : Fin 4) : H.colour b i ∈ roots k := by
  cases b
  · exact H.left.valid i
  exact H.right.valid i

theorem nz (b : Bool) (i : Fin 4) : H.colour b i ≠ 0 :=
  letter_ne_zero H.pair.hk (H.legal b i)

theorem valid (mem : z ∈ H.support) : z ∈ roots k := by
  rcases mem_insert.mp mem with rfl | h
  · exact one_pow _
  obtain ⟨⟨b,i,j⟩,_,rfl⟩ := mem_image.mp h
  change (H.colour b i / H.colour b j) ^ k = 1
  rw [div_pow, show H.colour b i ^ k = 1 from H.legal b i,
    show H.colour b j ^ k = 1 from H.legal b j, div_one]

theorem inverse (mem : z ∈ H.support) : z⁻¹ ∈ H.support := by
  rcases mem_insert.mp mem with rfl | h
  · exact mem_insert.mpr (.inl (inv_one))
  obtain ⟨⟨b,i,j⟩,he,rfl⟩ := mem_image.mp h
  exact mem_insert_of_mem (mem_image.mpr ⟨(b,j,i), (in_arcs _ _ _).mpr
    (Ne.symm ((in_arcs _ _ _).mp he)), (inv_div _ _).symm⟩)

theorem supported (t : G) (x : ℂ) (hx : x ∈ rowBag (correctedList A B t)) :
    x ^ 5 ∈ H.support := by
  have edge (b : Bool) (i j : Fin 4) : H.colour b i / H.colour b j ∈ H.support := by
    by_cases eq : i = j
    · rw [eq,div_self (H.nz _ _)]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨(b,i,j),(in_arcs _ _ _).mpr eq,rfl⟩)
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  rcases i with (_ | x) | (_ | x)
  · exact mem_insert.mpr (.inl (one_pow _))
  · change (A x * star (A (x * t))) ^ 5 ∈ H.support
    rw [H.left.ratio]
    exact edge false _ _
  · exact mem_insert.mpr (.inl (one_pow _))
  change (B x * star (B (x * t))) ^ 5 ∈ H.support
  rw [H.right.ratio]
  exact edge true _ _

end Display

end ConductorDescent.Interval.Nineteen
