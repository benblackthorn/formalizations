module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Cyc22DigitsLabelCentralFlatJetDuoDelayed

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

/-- The whole group ring, not its cyclotomic field quotient.
It has zero divisors. No equation in this ring is divided. -/
abbrev Bits := AddMonoidAlgebra (ZMod 2) F

/-- Unit point mass in the additive monoid algebra. -/
abbrev pulse (x : F) : Bits := AddMonoidAlgebra.single x 1
/-- Three point masses at the scaled labels. -/
abbrev bitRay (y : Labels) (a : F) : Vec Bits := fun i => pulse (a*y i)
/-- Cross product of the two triples of point masses. -/
abbrev forkAt (y : Labels) (a b : F) := axle (bitRay y a) (bitRay y b)

theorem pulse_zero : pulse 0 = 1 := rfl

theorem pulse_add (x y : F) : pulse (x+y) = pulse x * pulse y := by
  rw [pulse,pulse,pulse,AddMonoidAlgebra.single_mul_single,one_mul]

theorem bits_two : (2 : Bits) = 0 := by
  rw [← one_add_one_eq_two,← pulse_zero,pulse,← AddMonoidAlgebra.single_add,
    show (1 : ZMod 2)+1 = 0 by decide,AddMonoidAlgebra.single_zero]

theorem bits_neg (x : Bits) : -x = x := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← two_mul,bits_two,zero_mul]

theorem bits_square (x y : Bits) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,bits_two,zero_mul,zero_mul,add_zero]

theorem bits_cast (N : Keys) (a : F) : (ink N a : Bits) = 1 := by
  unfold ink
  split <;> simp only [Int.cast_neg,Int.cast_one,bits_neg]

/-- Four-corner cancellation is impossible for two true
differences. This is not an appeal to a domain instance. -/
theorem fork_product {a b c d : F} (hab : a ≠ b) (hcd : c ≠ d) :
    (pulse a - pulse b) * (pulse c - pulse d) ≠ 0 := by
  intro he
  have ht : pulse (a+c)+pulse (b+d) = pulse (a+d)+pulse (b+c) := by
    apply sub_eq_zero.mp
    simp only [pulse_add]
    calc
      _ = (pulse a - pulse b) * (pulse c - pulse d) := by ring
      _ = 0 := he
  rcases (AddMonoidAlgebra.single_add_single_inj (one_ne_zero : (1 : ZMod 2) ≠ 0)
    one_ne_zero).mp ht with
    z|⟨_,z,_⟩|⟨_,z,w⟩
  · exact hcd (add_left_cancel z.1)
  · exact hab (add_right_cancel z)
  · apply hab
    apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
    calc
      _ = (a+c)+(a+d)-(c+d) := by ring
      _ = _ := by rw [z,w]; ring

theorem orbit_bits (y : Labels) (u v a : F) :
    pairWith pulse (orbit y u v a) = act (bitRay y a) (forkAt y u v) := by
  rw [orbit_at,forkAt,axle_eval]
  simp only [bitRay,br,dotAt,pulse_add]
  ring

theorem binary_duo {N : Keys} {y t : Labels} {u v h k : F}
    (he : signedDuo N y t u v h k = 0) :
    (∑ a, act (bitRay y a) (forkAt y u v) * act (bitRay (-t) a) (forkAt (-t) h k)) = 0 := by
  have hp := congrArg (pairWith pulse) he
  simp only [signedDuo,map_sum,map_zero,multiple_at,bits_cast,one_mul,joinedOrbit,
    character_product pulse pulse_add,orbit_bits] at hp
  exact hp

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
