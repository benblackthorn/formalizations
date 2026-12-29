module

public import Cyc22ReverseOverlapReadout

/-! Control the two extra power rows algebraically without dividing by a frequency. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {E : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}

theorem Aligned.row_four (a : Aligned E G) (j : Fin 4) :
    response E G 4 j = -secondE (negative E) * response E G 2 j +
      thirdE (negative E) * response E G 1 j - fourthE (negative E) * response E G 0 j := by
  simp only [response, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fourth_root, a.centered]
  ring

theorem Aligned.row_five (a : Aligned E G) (j : Fin 4) :
    response E G 5 j = -secondE (negative E) * response E G 3 j +
      thirdE (negative E) * response E G 2 j - fourthE (negative E) * response E G 1 j := by
  simp only [response, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fifth_root, a.centered]
  ring

theorem Aligned.four_two (a : Aligned E G) :
    response E G 4 2 = -secondE (negative E) * 2 := by
  rw [a.row_four, a.low 2 (by decide), a.low 1 (by decide), a.low 0 (by decide)]
  rw [ite_eq_left (by decide : 2 = (2 : Fin 4).val),
    ite_eq_right (by decide : ¬ 1 = (2 : Fin 4).val),
    ite_eq_right (by decide : ¬ 0 = (2 : Fin 4).val)]
  rw [show ((2 : Fin 4).val.factorial : F) = 2 by decide]
  ring

theorem Aligned.four_three (a : Aligned E G) : response E G 4 3 = 0 := by
  rw [a.row_four, a.low 2 (by decide), a.low 1 (by decide), a.low 0 (by decide)]
  rw [ite_eq_right (by decide : ¬ 2 = (3 : Fin 4).val),
    ite_eq_right (by decide : ¬ 1 = (3 : Fin 4).val),
    ite_eq_right (by decide : ¬ 0 = (3 : Fin 4).val)]
  ring

theorem Aligned.five_three (a : Aligned E G) :
    response E G 5 3 = -secondE (negative E) * 6 := by
  rw [a.row_five, a.low 3 (by decide), a.low 2 (by decide), a.low 1 (by decide)]
  rw [ite_eq_left (by decide : 3 = (3 : Fin 4).val),
    ite_eq_right (by decide : ¬ 2 = (3 : Fin 4).val),
    ite_eq_right (by decide : ¬ 1 = (3 : Fin 4).val)]
  rw [show ((3 : Fin 4).val.factorial : F) = 6 by decide]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
