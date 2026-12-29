module

public import Cyc22PaleyBandSevenSingleFunctional
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic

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

namespace Factor

theorem digit_val {i : ℕ} (h : i < 11) : (i : F).val = i := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]

theorem five_initial (q : C22ProjectiveRoot) {K : Keys}
    (hk : K.card = 5) (r : F) (f : ℕ → ℂ) :
    ∃ A : Signal, Within K A ∧ ∀ j : ℕ, j < 5 → ft q A (r+j) = f j := by
  let T := (Finset.range 5).image (fun j : ℕ => r + (j : F))
  have ht : K.card = T.card := by
    unfold T
    rw [Finset.card_image_iff.mpr,Finset.card_range,hk]
    intro i hi j hj he
    have he' : (i : F) = (j : F) := add_left_cancel he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [← digit_val (i := i) (by omega),← digit_val (i := j) (by omega),he']
  obtain ⟨A,ha,hv⟩ := interpolate q ht (fun x => f (x-r).val)
  refine ⟨A,ha,?_⟩
  intro j hj
  have hm : r + (j : F) ∈ T := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  simpa only [add_sub_cancel_left,digit_val (i := j) (by omega)] using hv _ hm

theorem live_read {q : C22ProjectiveRoot} {A : Signal} {t : F}
    (h : ft q A t ≠ 0) : A ≠ 0 := by
  intro he
  exact h (by rw [he,ft_zero,Pi.zero_apply])

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
