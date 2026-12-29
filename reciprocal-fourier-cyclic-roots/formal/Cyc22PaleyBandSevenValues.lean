module

public import Cyc22PaleyBandSevenFamilies
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T : Masks}

/-- Thrice extendible squares occur in the first contact count three
times and the second three times. The third contact restores one copy. -/
theorem column_value (hT : T ∈ positiveSites q 7 7) :
    (if 7 < (base q T).2.card then (1 : ℤ) else 0) =
      (ways 7 8 7 (base q T) : ℤ) - (ways 7 9 7 (base q T) : ℤ) +
        ways 7 10 7 (base q T) := by
  have h := possibilities hT
  have hn : (base q T).2.card = 7 ∨ (base q T).2.card = 8 ∨
      (base q T).2.card = 9 ∨ (base q T).2.card = 10 := by omega
  simp only [ways, Nat.sub_self, Nat.choose_zero_right, one_mul]
  rcases hn with h|h|h|h <;> rw [h] <;> decide

theorem column_equation (q : C22ProjectiveRoot) :
    ((byColumn q).card : ℤ) =
      8 * ((positiveSites q 7 8).card : ℤ) -
      36 * ((positiveSites q 7 9).card : ℤ) +
      120 * ((positiveSites q 7 10).card : ℤ) := by
  rw [byColumn,← Finset.sum_boole]
  calc
    _ = ∑ T ∈ positiveSites q 7 7,
        ((ways 7 8 7 (base q T) : ℤ) - (ways 7 9 7 (base q T) : ℤ) +
          ways 7 10 7 (base q T)) :=
      Finset.sum_congr rfl fun _ ht => column_value ht
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        contacts q (le_refl 7) (by decide : 7 ≤ 8),
        contacts q (le_refl 7) (by decide : 7 ≤ 9),
        contacts q (le_refl 7) (by decide : 7 ≤ 10),
        show multiplicity 7 8 7 = 8 by decide,
        show multiplicity 7 9 7 = 36 by decide,
        show multiplicity 7 10 7 = 120 by decide]; rfl

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
