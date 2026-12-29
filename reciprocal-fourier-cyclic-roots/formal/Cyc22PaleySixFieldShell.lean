module

public import Cyc22PaleySixFieldCosine

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Omit the constant two, which cancels between the two sides. -/
@[expose] def shell (a : F) : List F :=
  [4*a,-(4*a),3*a,-(3*a),3*a,-(3*a),2*a,-(2*a),2*a,-(2*a),a,-a,a,-a]

theorem shell_read (q : C22ProjectiveRoot) (a : F) :
    readAt (capWave q) (shell a) = shapeH q a - 2 := by
  simp only [readAt,shell,shapeH,J]
  ring

theorem shell_four (a : F) : jet 4 (shell a) = 2*a^4 := by
  calc
    _ = 904*a^4 := by simp only [shell,readAt,jet]; ring
    _ = _ := by rw [show (904:F) = 2 by decide]

theorem shell_separate : ∀ a b : F, Separate a b → 2*a^4 ≠ 2*b^4 := by
  decide

theorem shapeH_ne (q : C22ProjectiveRoot) {a b : F} (hs : Separate a b) :
    shapeH q a ≠ shapeH q b := by
  intro h
  have hw : readAt (capWave q) (shell a) = readAt (capWave q) (shell b) := by
    rw [shell_read,shell_read,h]
  have he := jet_equal (u := shell a) (v := shell b) rfl hw 4
  rw [shell_four,shell_four] at he
  exact shell_separate a b hs he

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
