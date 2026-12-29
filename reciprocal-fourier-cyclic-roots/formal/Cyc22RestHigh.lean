module

public import Cyc22RestPeriod

/-! The three largest surviving coefficients are unchanged by reversing the character. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FiveSide
  renaming evenWave → pair

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Linear sum of the first and quadratic factor parameters. -/
@[expose] noncomputable def lin (a d : ℂ) := a+d
/-- Quadratic coefficient combining the cubic and quadratic factors. -/
@[expose] noncomputable def quadC (a b d : ℂ) := 1+b+a*d
/-- Square of the linear sum less the quadratic coefficient. -/
@[expose] noncomputable def remC (a b d : ℂ) := lin a d ^ 2 - quadC a b d

/-- Cubic expression for the first lower packet coefficient. -/
@[expose] noncomputable def high (a b d : ℂ) : ℂ :=
  -(lin a d)^3 + 2 * lin a d * quadC a b d - quadC b a d

/-- Packet coefficient mixing the quadratic coefficient and the remainder. -/
@[expose] noncomputable def nextC (a b d : ℂ) : ℂ :=
  quadC a b d * remC a b d - quadC b a d * lin a d + lin b d

/-- Lower packet coefficient with constant term negative one. -/
@[expose] noncomputable def low (a b d : ℂ) : ℂ :=
  -quadC b a d * remC a b d + lin b d * lin a d - 1

/-- Packet coefficient at zero obtained from the reversed linear sum. -/
@[expose] noncomputable def lower (a b d : ℂ) : ℂ :=
  lin b d * remC a b d - lin a d

/-- Negated remainder used at the final packet site. -/
@[expose] noncomputable def lastC (a b d : ℂ) : ℂ := -remC a b d

theorem unchanged {a b d : ℂ} (h : (a+b+d)*(1+(a+b)) = 1)
    (g : a*b+(a+b) = d^2) :
    high a b d = high b a d ∧ nextC a b d = nextC b a d := by
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = (a-b)*((1-(a+b+d)*(1+(a+b))) + (a*b+(a+b)-d^2)) := by
        unfold high lin quadC
        ring
      _ = 0 := by rw [h, g]; ring
  · apply sub_eq_zero.mp
    calc
      _ = (a-b)*(-d*(1-(a+b+d)*(1+(a+b))) - (d-1)*(a*b+(a+b)-d^2)) := by
        unfold nextC remC lin quadC
        ring
      _ = 0 := by rw [h, g]; ring

theorem same_high (q : C22ProjectiveRoot) {u : F} (hu : u ≠ 0) :
    high (sum3 q u) (sum3 q (-u)) (pair q u 5) =
      high (sum3 q (-u)) (sum3 q u) (pair q u 5) ∧
    nextC (sum3 q u) (sum3 q (-u)) (pair q u 5) =
      nextC (sum3 q (-u)) (sum3 q u) (pair q u 5) :=
  unchanged (first_relation q hu) (second_relation q hu)

/-- Product of the cubic and the two quadratic seed factors. -/
@[expose] noncomputable def product (a b d z : ℂ) : ℂ :=
  (z^3-a*z^2+b*z-1)*(z^2-d*z+1)*(z^2+lin a d*z+remC a b d)

theorem expand (a b d z : ℂ) :
    product a b d z = z^7 + high a b d*z^4 + nextC a b d*z^3 +
      low a b d*z^2 + lower a b d*z + lastC a b d := by
  unfold product high nextC low lower lastC remC lin quadC
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
