module

public import ConductorDescent.Interval.Peak.FortyThree
import ConductorDescent.Interval.Normalization
import Mathlib.Logic.Equiv.Sum
import ConductorDescent.Interval.Peak.Separation
import ConductorDescent.Interval.PrimitivePatterns
import Mathlib.Tactic.NormNum.Prime

/-!
# A primitive input with unequal speeds on forty-three sites

Use the partition of zero and the nonsquares. At every lag the
uncoloured counts for nonzero height differences are divisible by
eleven even for speeds one and three. Colouring each slot
bijectively supplies all the hypotheses of the primitive motion criterion.
The two different speeds prevent the pooled lags from staying fixed.
-/

public section

namespace ConductorDescent.Interval.Peak.Balanced.FortyThree

open Boundary

/-- Extend the partition of the 43 times by putting the extra occurrence in the marked slot. -/
def block : Option Time → Idx := fun i => i.elim none tag

theorem eleven : ∀ i, Fintype.card {x : Option Time // block x = i} = 11 := by
  decide +kernel

/-- Colour each of the four completed slots, moving the white letter
to the added position within the marked slot. -/
noncomputable def coloured : Slots 11 (Fin 3) Time := by
  have card := encard_roots (by decide : 0 < 11)
  let : Fintype (Phase 11) := (Set.finite_of_encard_eq_coe card).fintype
  have size : Fintype.card (Phase 11) = 11 := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
    exact Nat.cast_injective card
  let label (i : Idx) : {x : Option Time // block x = i} ≃ Phase 11 :=
    Fintype.equivOfCardEq ((eleven i).trans size.symm)
  let e := (Equiv.sigmaFiberEquiv block).symm.trans (Equiv.sigmaEquivProdOfEquiv label)
  let white : Phase 11 := ⟨1, one_pow 11⟩
  classical
  let c := Equiv.swap (e none).2 white
  refine ⟨e.trans ((Equiv.refl _).prodCongr c), rfl, ?_⟩
  change (c (e none).2).val = 1
  rw [show c (e none).2 = white from Equiv.swap_apply_left _ _]

theorem slot_coloured : coloured.slot = tag := (rfl)

end ConductorDescent.Interval.Peak.Balanced.FortyThree

namespace ConductorDescent.Examples

open Interval.Peak.Balanced.FortyThree

/-- This specializes the criterion to a primitive input satisfying all
its hypotheses. It does not require a Legendre pair to exist. -/
theorem motion_at_forty_three :
    let P : OrderedRows Time := (coloured.letter, coloured.letter)
    let U : SiteHeights Time := (coloured.lift ![1,1,0], coloured.lift ![3,3,0])
    coloured.slot = tag ∧ CycleHeights 11 P.1 U.1 ![1,1,0] ∧ CycleHeights 11 P.2 U.2 ![3,3,0] ∧
      ¬ PreservesPooledLags P U := by
  intro P U
  have order : Fintype.card Time = 4 * 11 - 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have left := coloured.lifting ![1,1,0]
  have right := coloured.lifting ![3,3,0]
  have rule := primitive_patterns 11 Time (by norm_num) le_rfl order (fun _ => inferInstance)
    P U ![1,1,0] ![3,3,0] left right
    (fun d dv _ => Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dv 0)))
  exact ⟨slot_coloured, left, right, fun h => unequal_speeds (rule.mp h).1.2⟩

end ConductorDescent.Examples
