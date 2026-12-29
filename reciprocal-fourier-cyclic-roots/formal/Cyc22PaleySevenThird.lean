module

public import Cyc22PaleySixFieldWord

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open SixField (readAt read_append jet jet_equal)

/-- Four linear combinations of the two pairs of entries. -/
@[expose] def wingList (a b x y z w : F) : List F :=
  [a*x+b*z,a*y+b*w,b*x+a*w,b*y+a*z]

/-- Difference of the wave values at two equally scaled residues. -/
@[expose] def changeAt (q : C22ProjectiveRoot) (a x y : F) : ℂ :=
  capWave q (a*x) - capWave q (a*y)

theorem wing_wave (q : C22ProjectiveRoot) (a b x y z w : F) :
    readAt (capWave q) (wingList a b x y z w) -
      readAt (capWave q) (wingList b a x y z w) =
    changeAt q a x y * changeAt q b z w - changeAt q b x y * changeAt q a z w := by
  simp only [readAt,wingList,capWave_add,changeAt]
  ring

theorem wing_third (a b x y z w : F) :
    jet 3 (wingList a b x y z w) - jet 3 (wingList b a x y z w) =
    3*a*b*(b-a)*(x-y)*(z^2-w^2-(x+y)*(z-w)) := by
  simp only [jet,readAt,wingList]
  ring

private theorem jet_append (u v : List F) : jet 3 (u++v) = jet 3 u + jet 3 v :=
  read_append (fun t : F => t^3) u v

theorem shifted_third {q : C22ProjectiveRoot} {a b x y z w u v : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hxy : x ≠ y)
    (he : changeAt q a x y * (changeAt q b z w + changeAt q b u v) =
      changeAt q b x y * (changeAt q a z w + changeAt q a u v)) :
    z^2-w^2+(u^2-v^2) = (x+y)*(z-w+(u-v)) := by
  have hw : readAt (capWave q) (wingList a b x y z w ++ wingList a b x y u v) =
      readAt (capWave q) (wingList b a x y z w ++ wingList b a x y u v) := by
    rw [read_append,read_append,← sub_eq_zero,add_sub_add_comm,wing_wave,wing_wave]
    rw [mul_add,mul_add] at he
    rw [sub_add_sub_comm,he,sub_self]
  have hj := jet_equal
    (u := wingList a b x y z w ++ wingList a b x y u v)
    (v := wingList b a x y z w ++ wingList b a x y u v) rfl hw 3
  have hn : 3*a*b*(b-a)*(x-y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (show (3 : F) ≠ 0 by decide) ha) hb) (sub_ne_zero.mpr hab.symm)) (sub_ne_zero.mpr hxy)
  rw [jet_append,jet_append,← sub_eq_zero,add_sub_add_comm,wing_third,wing_third,
    ← mul_add] at hj
  have hz := (mul_eq_zero.mp hj).resolve_left hn
  rw [sub_add_sub_comm,← mul_add,sub_eq_zero] at hz
  exact hz

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
