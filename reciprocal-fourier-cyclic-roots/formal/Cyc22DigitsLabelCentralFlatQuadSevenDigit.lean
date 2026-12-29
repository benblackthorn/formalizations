module

public import Cyc22DigitsLabelCentralFlatQuadSevenCenter
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

open Unwind

variable {s t : Tile} {K L A B : Keys} {a d x w : F}

/-- A scalar digit attached to one key of a carrier, using the
same two reference sets for both signed colours. -/
abbrev placeDigit (K L : Keys) (i : F) :=
  if axis K L = 0 then (i-mid K)^2 / turn K 2 else (i-mid K) / axis K L

theorem move_digit (w : F) (hd : d ≠ 0) (hk : HasSize K) (hl : HasSize L) (i : F) :
    placeDigit (changeKeys w d K) (changeKeys w d L) (changeKey w d i) =
      placeDigit K L i := by
  unfold placeDigit
  rw [move_axis w hd hk hl,move_mid w hd hk,move_turn w hd hk,
    changeKey,add_sub_add_left_eq_sub,← mul_sub]
  by_cases he : axis K L = 0
  · simp only [he,mul_zero,ite_true]
    rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  rw [ite_eq_right (mul_ne_zero hd he),ite_eq_right he,mul_div_mul_left _ _ hd]

/-- Binary encoding using the digit position assigned to each residue. -/
abbrev encode (K L A : Keys) : ℕ :=
  ∑ i ∈ A, 2^(placeDigit K L i).val

theorem move_encode (w : F) (hd : d ≠ 0) (hk : HasSize K) (hl : HasSize L) (A : Keys) :
    encode (changeKeys w d K) (changeKeys w d L) (changeKeys w d A) = encode K L A := by
  unfold encode
  rw [move_sum (fun i => (2 : ℕ)^(placeDigit (changeKeys w d K) (changeKeys w d L) i).val)
    w hd]
  exact Finset.sum_congr rfl fun i _ => by rw [move_digit w hd hk hl]

theorem move_inter (w : F) (hd : d ≠ 0) (K L : Keys) :
    changeKeys w d K ∩ changeKeys w d L = changeKeys w d (K ∩ L) := by
  ext z
  obtain ⟨i,hi⟩ := (changeEquiv w hd).surjective z
  change changeKey w d i = z at hi
  subst z
  rw [Finset.mem_inter,change_mem w hd,change_mem w hd,change_mem w hd,Finset.mem_inter]

theorem move_rest (w : F) (hd : d ≠ 0) (K L : Keys) :
    (changeKeys w d K ∪ changeKeys w d L)ᶜ = changeKeys w d (K ∪ L)ᶜ := by
  rw [changed_compl w hd,changed_union]

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
