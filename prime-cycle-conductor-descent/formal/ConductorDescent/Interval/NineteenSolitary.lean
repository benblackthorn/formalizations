module

public import ConductorDescent.Interval.NineteenBlocks
public import ConductorDescent.Interval.NineteenResidue
import ConductorDescent.SmallNorm.InverseCounts

/-!
# Crossings at a label borne by just one directed pair

Such a label counts precisely the translates between its blocks.
The packing gives the same residue at every clean label of the
long subgroup, including the reverse label.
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
  {H : Display k A B}

/-- A directed pair which alone bears a clean label. -/
structure Solitary (H : Display k A B) (q : ℕ) (e : Arc) : Prop where
  legal : e ∈ arcs
  clean : Clean H.support q (H.ratio e)
  alone : ∀ d ∈ arcs, H.ratio d = H.ratio e → d = e

namespace Solitary

variable {b : Bool} {i j : Fin 4} (h : Solitary H q (b,i,j))
include h

theorem ne : H.ratio (b,i,j) ≠ 1 := (in_ordinary.mp h.clean.1).1

theorem diff : i ≠ j := (in_arcs _ _ _).mp h.legal

theorem reverse : Solitary H q (b,j,i) := by
  refine ⟨(in_arcs _ _ _).mpr h.diff.symm, ?_, ?_⟩
  · have inv := h.clean.inverse
    rwa [Display.ratio, inv_div] at inv
  rintro ⟨d,x,y⟩ mem eq
  have rev : H.ratio (d,y,x) = H.ratio (b,i,j) := by
    simpa only [Display.ratio,inv_div] using congrArg Inv.inv eq
  have uniq := h.alone _ ((in_arcs _ _ _).mpr (((in_arcs _ _ _).mp mem).symm)) rev
  cases uniq
  rfl

private theorem value (d : Bool) (x y : Fin 4) :
    H.colour d x / H.colour d y = H.ratio (b,i,j) ↔ d = b ∧ x = i ∧ y = j := by
  constructor
  · intro eq
    have diff : x ≠ y := by
      intro same
      rw [same,div_self (H.nz _ _)] at eq
      exact h.ne eq.symm
    simpa only [Prod.mk.injEq] using h.alone (d,x,y) ((in_arcs _ _ _).mpr diff) eq
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem count (t : G) : powerCount 5 (H.ratio (b,i,j)) (rowBag (correctedList A B t)) =
    cuts (H.block b i) (H.block b j) t := by
  have left (x y : Fin 4) : H.left.label x / H.left.label y = H.ratio (b,i,j) ↔
      false = b ∧ x = i ∧ y = j := h.value false x y
  have right (x y : Fin 4) : H.right.label x / H.right.label y = H.ratio (b,i,j) ↔
      true = b ∧ x = i ∧ y = j := h.value true x y
  rw [away_count h.ne, products, products, powerCount_row, powerCount_row, cuts]
  simp only [H.left.ratio,H.right.ratio,left,right]
  cases b <;> simp [Display.block,Quartet.places,
    filter_filter,card_filter,-sum_boole]

theorem congruent (big : Major H q) (t : G) :
    cuts (H.block b i) (H.block b j) t⁻¹ % 5 = cuts (H.block b i) (H.block b j) t % 5 := by
  by_cases eq : t = 1
  · simp [eq]
  obtain ⟨L,pack⟩ := H.pair.lag eq
  rw [← h.count, ← h.count,
    inverse_count H.pair.odd.pos H.pair.row H.pair.swap.row h.ne,
    h.clean.inverse.residue big pack, h.clean.residue big pack]

end Solitary

end ConductorDescent.Interval.Nineteen
