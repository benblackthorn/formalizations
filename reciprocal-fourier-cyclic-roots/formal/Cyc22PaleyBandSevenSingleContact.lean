module

public import Cyc22PaleyBandSevenSingleTen
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

variable {q : C22ProjectiveRoot} {T : Masks}

/-- Positive seven-by-seven masks with a ten-column base. -/
@[expose] def tenShadow (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter fun T => (base q T).2.card = 10

theorem shadow_iff :
    T ∈ tenShadow q ↔ T ∈ byColumn q ∧ majority T.1 = 6 := by
  constructor
  · intro h
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp h
    exact (ten_iff ht).mp hc
  · rintro ⟨ht,hm⟩
    have hp := (Finset.mem_filter.mp ht).1
    exact Finset.mem_filter.mpr ⟨hp,(ten_iff hp).mpr ⟨ht,hm⟩⟩

theorem ten_value (ht : T ∈ positiveSites q 7 7) :
    (if (base q T).2.card = 10 then (1 : ℤ) else 0) =
      (ways 7 10 7 (base q T) : ℤ) := by
  have h := possibilities ht
  have hn : (base q T).2.card = 7 ∨ (base q T).2.card = 8 ∨
      (base q T).2.card = 9 ∨ (base q T).2.card = 10 := by omega
  simp only [ways,Nat.sub_self,Nat.choose_zero_right,one_mul]
  rcases hn with h|h|h|h <;> rw [h] <;> decide

/-- Independent of any tight or whole-square numeric target.
The orientation is unchanged from seven_ten_count. -/
theorem shadow_count (q : C22ProjectiveRoot) : (tenShadow q).card = 116160 := by
  have h : ((tenShadow q).card : ℤ) = 120 * ((positiveSites q 7 10).card : ℤ) := by
    rw [tenShadow,← Finset.sum_boole]
    calc
      _ = ∑ T ∈ positiveSites q 7 7, (ways 7 10 7 (base q T) : ℤ) :=
        Finset.sum_congr rfl fun _ ht => ten_value ht
      _ = _ := by
        rw [contacts q (le_refl 7) (by decide : 7 ≤ 10),
          show multiplicity 7 10 7 = 120 by decide]; rfl
  rw [seven_ten_count] at h
  omega

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
