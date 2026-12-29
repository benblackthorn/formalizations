module

public import Cyc22PaleyBandSevenSingleGrades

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

open Polynomial IntegralJet

variable {K H N : Keys} {u : IntegralDual K} {b : F[X]} {v : ↥H → F[X]}

variable {A B C : F}

theorem Packet.mass (P : Packet u H N b v) (hh : ∀ x ∈ H, weight A B C x = 0) :
    mu A B C N 0 = 0 := by
  have e := mix_recur hh N b v 0 0
  change mixAt N b v 4 0 + A*mixAt N b v 2 0 +
    B*mixAt N b v 1 0 + C*mixAt N b v 0 0 = _ at e
  rw [P.low (r := 4) (j := 0) (by decide),P.low (r := 2) (j := 0) (by decide),
    P.low (r := 1) (j := 0) (by decide),P.low (r := 0) (j := 0) (by decide)] at e
  apply mul_left_cancel₀ P.unit
  linear_combination -e

theorem Packet.four_zero (P : Packet u H N b v) (hh : ∀ x ∈ H, weight A B C x = 0)
    {j : ℕ} (hj : j ≤ 2) : mixAt N b v 4 j = 0 := by
  have e := mix_recur hh N b v 0 j
  change mixAt N b v 4 j + A*mixAt N b v 2 j +
    B*mixAt N b v 1 j + C*mixAt N b v 0 j = _ at e
  rw [P.mass hh,P.low (r := 2) (j := j) (by omega),
    P.low (r := 1) (j := j) (by omega),P.low (r := 0) (j := j) (by omega)] at e
  linear_combination e

theorem Packet.five_read (P : Packet u H N b v) (hh : ∀ x ∈ H, weight A B C x = 0)
    {j : ℕ} (hj : j ≤ 1) : mixAt N b v 5 j = b.coeff j * mu A B C N 1 := by
  have e := mix_recur hh N b v 1 j
  change mixAt N b v 5 j + A*mixAt N b v 3 j +
    B*mixAt N b v 2 j + C*mixAt N b v 1 j = _ at e
  rw [P.low (r := 3) (j := j) (by omega),
    P.low (r := 2) (j := j) (by omega),P.low (r := 1) (j := j) (by omega)] at e
  linear_combination e

theorem Packet.six_read (P : Packet u H N b v) (hh : ∀ x ∈ H, weight A B C x = 0)
    {j : ℕ} (hj : j ≤ 1) : mixAt N b v 6 j = b.coeff j * mu A B C N 2 := by
  have e := mix_recur hh N b v 2 j
  change mixAt N b v 6 j + A*mixAt N b v 4 j +
    B*mixAt N b v 3 j + C*mixAt N b v 2 j = _ at e
  rw [P.four_zero hh (j := j) (by omega),
    P.low (r := 3) (j := j) (by omega),P.low (r := 2) (j := j) (by omega)] at e
  linear_combination e

theorem Packet.seven_read (P : Packet u H N b v) (hh : ∀ x ∈ H, weight A B C x = 0) :
    mixAt N b v 7 0 = b.coeff 0 * (mu A B C N 3 - A * mu A B C N 1) := by
  have e := mix_recur hh N b v 3 0
  change mixAt N b v 7 0 + A*mixAt N b v 5 0 +
    B*mixAt N b v 4 0 + C*mixAt N b v 3 0 = _ at e
  rw [P.five_read hh (j := 0) (by decide),
    P.low (r := 4) (j := 0) (by decide),P.low (r := 3) (j := 0) (by decide)] at e
  linear_combination e

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
