module

public import Cyc22DigitsLabelCentralFlatJetDuoCarry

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem duo_move_iff (r : F) {d : F} (hd : d ≠ 0) (s : F) {b : F} (hb : b ≠ 0)
    (N : Keys) (y t : Labels) (u v h k : F) :
    signedDuo (changeKeys r d N) (changeThree s b y) (changeThree s b t)
      (changeKey r d u) (changeKey r d v) (changeKey r d h) (changeKey r d k) = 0 ↔
      signedDuo N y t u v h k = 0 := by
  constructor
  · intro he
    funext x
    rw [← duo_coeff r hd s hb N y t u v h k x,he]; rfl
  intro he
  funext z
  obtain ⟨x,hx⟩ := (changeEquiv (duoOffset r d s b y t u v h k)
    (mul_ne_zero hb hd)).surjective z
  change duoOffset r d s b y t u v h k+b*d*x = z at hx
  rw [← hx,duo_coeff r hd s hb N y t u v h k x,he]; rfl

/-- Second label triple translated by the negative mean of the first. -/
abbrev startAt (y t : Labels) := changeThree (-mean y) 1 t

theorem restore_at (y t : Labels) : changeThree (mean y) 1 (startAt y t) = t := by
  funext i
  simp [startAt,changeThree,changeKey]

theorem start_clean (y : Labels) (ht : Clean t) : Clean (startAt y t) :=
  move_clean _ one_ne_zero ht

theorem start_mean (y : Labels) : mean (startAt y y) = 0 := by
  rw [startAt,change_mean,one_mul,neg_add_cancel]

theorem second_mean (y t : Labels) : mean (startAt y t) = mean t-mean y := by
  rw [startAt,change_mean,one_mul,sub_eq_add_neg,add_comm]

/-- Restore the physical equations with all original row
labels. The column map is common to both alternants. -/
theorem pull_duo (r : F) {d : F} (hd : d ≠ 0)
    (he : signedDuo (changeKeys r d N) y t (changeKey r d u) (changeKey r d v)
      (changeKey r d h) (changeKey r d k) = 0) :
    signedDuo N (startAt y y) (startAt y t) u v h k = 0 := by
  apply (duo_move_iff r hd (mean y) one_ne_zero N (startAt y y) (startAt y t)
    u v h k).mp
  rw [restore_at,restore_at]
  exact he

theorem restore_drift {a d c : F}
    (he : rawDrift a d c (startAt y y) (startAt y t)) : rawDrift a d c y t := by
  rw [rawDrift,start_mean,second_mean,sub_zero] at he
  simpa only [startAt,change_square,change_cube,one_pow,one_mul] using he

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
