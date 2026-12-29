module

public import Cyc22DigitsLabelCentralFlatJetDuoFibreCheck

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Frequency map x↦r+dx, row map x↦s+bx. The anchor
shift is the same for every signed singleton. -/
abbrev duoOffset (r d s b : F) (y t : Labels) (u v h k : F) :=
  s*d*((u+v)-(h+k))+b*r*(total y-total t)

theorem duo_nested (g : CoeffRow) (r d s b : F) (y t : Labels) (u v h k i : F) :
    pairWith g (joinedOrbit (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
      (changeKey r d i)) =
      pairWith (fun x => g (duoOffset r d s b y t u v h k+b*d*x))
        (joinedOrbit y t u v h k i) := by
  rw [joinedOrbit,joinedOrbit,nested_pair,nested_pair,moved_neg,moved_orbit]
  have he (x z : F) :
      unitShift r d s b y u v i + b*d*x +
          (unitShift r d (-s) b (-t) h k i + b*d*z) =
      duoOffset r d s b y t u v h k + b*d*(x+z) := by
    rw [unitShift,unitShift,total_neg,duoOffset]
    ring
  simp only [moved_orbit,he]

variable {d b : F} (r : F) (hd : d ≠ 0)

include hd in
theorem duo_carried (s b : F) (g : CoeffRow) (N : Keys) (y t : Labels) (u v h k : F) :
    pairWith g (signedDuo (changeKeys r d N) (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)) =
      pairWith (fun x => g (duoOffset r d s b y t u v h k+b*d*x))
        (signedDuo N y t u v h k) := by
  have hp (f : F → ℤ) : (∑ x, f x) = ∑ x, f (changeKey r d x) :=
    (Equiv.sum_comp (changeEquiv r hd) f).symm
  simp only [signedDuo,map_sum,multiple_at,Int.cast_id]
  rw [hp (fun i => ink (changeKeys r d N) i *
    pairWith g (joinedOrbit (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k) i))]
  simp only [pigment r hd,duo_nested]

include hd in
theorem duo_coeff (s : F) (hb : b ≠ 0) (N : Keys) (y t : Labels) (u v h k x : F) :
    signedDuo (changeKeys r d N) (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k)
      (duoOffset r d s b y t u v h k+b*d*x) = signedDuo N y t u v h k x := by
  let e := duoOffset r d s b y t u v h k
  have hs : (fun w => spot (e+b*d*x) (e+b*d*w)) = spot x := by
    funext w
    have hi : (e+b*d*x = e+b*d*w) ↔ x = w :=
      ⟨fun f => mul_left_cancel₀ (mul_ne_zero hb hd) (add_left_cancel f),
        fun f => by rw [f]⟩
    simp only [spot,hi]
  rw [← read_all (signedDuo (changeKeys r d N) (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k))
      (e+b*d*x),duo_carried r hd,hs,read_all]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
