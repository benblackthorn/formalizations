module

public import Cyc22SquareKeelVacancyEquiv

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Replacement of the values at two given positions. -/
@[expose] noncomputable def loadTwo (i j : Key) (x y : ℂ) (d : Key → ℂ) (t : Key) :=
  if t=i then x else if t=j then y else d t

theorem within_pair {E : Finset Key} {i j t : Key} (fi : i∉E) (fj : j∉E)
    (x y : ℂ) (d : Key → ℂ) (e : t∈E) : loadTwo i j x y d t=d t := by
  have n : t≠i := by rintro rfl; exact fi e
  have m : t≠j := by rintro rfl; exact fj e
  simp [loadTwo,n,m]

/-- Sum of the direct character contribution and the weighted burst contribution. -/
@[expose] noncomputable def charge (q : ℂ) (E Y N : Finset Key)
    (d v : Key → ℂ) (z : Key) :=
  (∑ t∈E,d t*W q (-z*t))+(∑ y∈Y,v y*burst (W q) N y z)

theorem free_charge (q : ℂ) {E : Finset Key} {i j : Key}
    (ij : i≠j) (fi : i∉E) (fj : j∉E) (Y N : Finset Key) (d v : Key → ℂ)
    (z : Key) :
    charge q (insert i (insert j E)) Y N d v z =
    d i * another q i z + d j * another q j z + charge q E Y N d v z := by
  unfold charge another
  rw [Finset.sum_insert (by simp [ij,fi]),Finset.sum_insert fj]
  ring

theorem insert_charge (q : ℂ) {E : Finset Key} {i j : Key}
    (ij : i≠j) (fi : i∉E) (fj : j∉E) (Y N : Finset Key) (d v : Key → ℂ)
    (x y : ℂ) (z : Key) :
    charge q (insert i (insert j E)) Y N (loadTwo i j x y d) v z =
    x * another q i z + y * another q j z + charge q E Y N d v z := by
  rw [free_charge q ij fi fj,show loadTwo i j x y d i=x by simp [loadTwo],
    show loadTwo i j x y d j=y by simp [loadTwo,Ne.symm ij]]
  unfold charge
  have e : (∑ t∈E,loadTwo i j x y d t*W q (-z*t))=(∑ t∈E,d t*W q (-z*t)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [within_pair fi fj x y d ht]
  rw [e]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
