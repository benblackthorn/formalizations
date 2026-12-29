module

public import Cyc22DigitsLabelCentralFlatQuadSevenScarce
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- Ordered row of four coordinates. The order is shared by each
determinant in a signed sum. -/
abbrev Row (K : Type) := Fin 4 → K

variable {K : Type} [CommRing K]

/-- Four-row determinant with the two possible new labels last. -/
@[expose] def blade (a b c d : Row K) : K :=
  Matrix.detRowAlternating ![a,b,c,d]

theorem blade_matrix (a b c d : Row K) :
    blade a b c d = (Matrix.of ![a,b,c,d]).det := rfl

theorem blade_zero (a b c d : Row K) {i j : Fin 4} (hij : i ≠ j)
    (h : ![a,b,c,d] i = ![a,b,c,d] j) :
    blade a b c d = 0 :=
  Matrix.detRowAlternating.map_eq_zero_of_eq _ h hij

theorem blade_flip (a b c d : Row K) : blade a b c d = - blade a b d c := by
  have e : ![a,b,c,d] = ![a,b,d,c] ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext i
    fin_cases i <;> rfl
  unfold blade
  rw [e]
  apply eq_neg_of_add_eq_zero_left
  exact Matrix.detRowAlternating.map_swap_add _ (by decide : (2 : Fin 4) ≠ 3)

theorem last_set (a b c d : Row K) :
    ![a,b,c,d] = Function.update ![a,b,c,(0 : Row K)] (3 : Fin 4) d := by
  funext i
  fin_cases i <;> rfl

theorem blade_smul (a b c d : Row K) (k : K) :
    blade a b c (k • d) = k * blade a b c d := by
  unfold blade
  rw [last_set a b c (k • d),last_set a b c d,AlternatingMap.map_update_smul,smul_eq_mul]

theorem blade_sub (a b c d e : Row K) :
    blade a b c (d-e) = blade a b c d - blade a b c e := by
  unfold blade
  rw [last_set a b c (d-e),last_set a b c d,last_set a b c e,
    AlternatingMap.map_update_sub]

theorem blade_sum {I : Type} (a b c : Row K) (S : Finset I) (u : I → Row K) :
    blade a b c (∑ z ∈ S, u z) = ∑ z ∈ S, blade a b c (u z) := by
  unfold blade
  rw [last_set a b c (∑ z ∈ S, u z),AlternatingMap.map_update_sum]
  exact Finset.sum_congr rfl fun z _ => congrArg Matrix.detRowAlternating
    (last_set a b c (u z)).symm

theorem blade_sub_first (a b c d e : Row K) :
    blade a b (c-d) e = blade a b c e - blade a b d e := by
  rw [blade_flip a b (c-d),blade_sub,blade_flip a b c e,blade_flip a b d e]
  ring

theorem blade_scale_first (a b c d : Row K) (k : K) :
    blade a b (k • c) d = k * blade a b c d := by
  rw [blade_flip a b (k • c),blade_smul,blade_flip a b c d]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
