module

public import Order25ProfileRawMatrix
public import Order25ProfileOrdinaryFibre
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Basic

/-! Express the orbit count in a profile fibre as an average over the profile stabilizer. -/

public section

-- Use the commutative ring structure on the phase field in all the linear maps.
attribute [local instance high] CommRing.toRing

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct.Physical

open scoped BigOperators Classical
open Module Offsets
open LegendrePairs.Order25.Lines.Orbit
  (Gamma Raw Stable Returns stable_iff mass moveRaw project project_onto mass_nat)
open LegendrePairs.Order25.Lines.Orbit.Pointed
  (Stabilizer OrdinaryFibre local_average)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem stable_descend_project (g : Gamma) (L : Labels)
    (hg : Stable g L) (X : Raw) :
    fixedDescend g L hg (project (read L) X) = project (read L) (moveRaw g X) :=
  fixedDescend_pack g L hg X

/-- Actual return to the same physical phase page, not a raw fixed offset. -/
theorem returns_iff_kernel_physical (g : Gamma) (L : Labels) (hg : Stable g L)
    (z : Space L) :
    Returns g L z ↔ z ∈ LinearMap.ker (fixedDescend g L hg - LinearMap.id) := by
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  constructor
  · intro hr
    obtain ⟨X,hX⟩ := project_onto (read L) z
    exact (congrArg (fixedDescend g L hg) hX.symm).trans
      ((stable_descend_project g L hg X).trans (hr X hX))
  · intro hz X hX
    rw [← stable_descend_project g L hg X,hX,hz]

/-- Exact number of fixed phase pages of this original stable actor. -/
theorem physical_fixed_kernel_card (g : Gamma) (L : Labels) (hg : Stable g L) :
    Nat.card ↥(LinearMap.ker (fixedDescend g L hg - LinearMap.id)) =
      5 ^ (25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank) := by
  have hm : mass g L = Nat.card ↥(LinearMap.ker (fixedDescend g L hg - LinearMap.id)) :=
    (mass_nat g L).trans
      (Nat.card_congr (Equiv.subtypeEquivRight (returns_iff_kernel_physical g L hg)))
  exact hm.symm.trans (mass_matrixAt g L hg)

/-- Both dimensions are the same raw codimension, with no supplied rank
or asserted equality of cardinalities of unrelated carriers. -/
theorem physical_fixed_cokernel_dimensions (g : Gamma) (L : Labels) (hg : Stable g L) :
    (finrank F ↥(LinearMap.ker (fixedDescend g L hg - LinearMap.id)) =
      25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank) ∧
    (finrank F (Space L ⧸ LinearMap.range (fixedDescend g L hg - LinearMap.id)) =
      25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank) := by
  constructor
  · apply Nat.pow_right_injective (show 2 ≤ (5 : ℕ) by decide)
    exact (weight _).symm.trans (physical_fixed_kernel_card g L hg)
  · apply Nat.pow_right_injective (show 2 ≤ (5 : ℕ) by decide)
    exact (mass_cokernel g L hg).symm.trans (mass_matrixAt g L hg)

/-- Denominator-cleared Burnside on this fixed physical profile, not on
its whole profile orbit or the full ambient actor group. -/
theorem physical_fixed_fibre_burnside (L : Labels) :
    (∑ a : Stabilizer L, (5 : ℕ) ^
      (25 - (matrixAt (read L) a.val.1 a.val.2.1.val a.val.2.2).rank)) =
    Nat.card (Stabilizer L) * Nat.card (OrdinaryFibre (read L)) := by
  have hm (a : Stabilizer L) := mass_matrixAt a.val L a.property
  simpa only [hm] using local_average L

private theorem physical_stabilizer_card_pos (L : Labels) : 0 < Nat.card (Stabilizer L) := by
  let a : Gamma := (Equiv.refl F,⟨1,one_ne_zero⟩,0)
  have ha : Stable a L := by
    apply (stable_iff a L).mpr
    intro k
    change normal (L ((1 : F)*k+0)).val = L k
    simpa only [one_mul,add_zero] using normal_line (L k)
  let : Nonempty (Stabilizer L) := ⟨⟨a,ha⟩⟩
  exact Nat.card_pos

theorem physical_fixed_fibre_average (L : Labels) :
    (∑ a : Stabilizer L, (5 : ℕ) ^
      (25 - (matrixAt (read L) a.val.1 a.val.2.1.val a.val.2.2).rank)) /
      Nat.card (Stabilizer L) = Nat.card (OrdinaryFibre (read L)) :=
  Nat.div_eq_of_eq_mul_right (physical_stabilizer_card_pos L)
    (physical_fixed_fibre_burnside L)

end Order25.RowIncidence.Geometry.CountAct.Physical
end
