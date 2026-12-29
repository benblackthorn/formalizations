module

public import Cyc22CenteredCoefficients

/-! One explicit interface for the remaining same-root Taylor supply. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

/-- The geometry and complementary factorization data, with no coefficient
comparisons inferred from a modular leading witness. -/
structure Chart (j : Jet) : Prop where
  fifth : j.t * ((j.t ^ 2 + 2) * (j.t ^ 2 + 3)) = 0
  avoided : j.r ≠ 0 → (j.r - j.t) ^ 2 = 1
  centered : j.d = -2 * j.t
  active : j.E ≠ 0
  phase : j.c ^ 2 =
    2 * (j.t ^ 2 + 6) * (j.t ^ 4 + 3 * j.t ^ 2 - 1) + (j.t ^ 3 + 7 * j.t) ^ 2 -
      (7 * j.t ^ 6 + 35 * j.t ^ 4 + 21 * j.t ^ 2 + 1)
  sign : j.c ≠ 3
  unit : 1 + j.E = j.J ∨ 1 + j.E = -j.J
  coeff6 : j.D - j.A + 2 * j.u * j.v = 0
  coeff5 : j.B + j.u * (j.u ^ 2 - j.w) - j.v ^ 2 - j.w * j.u = 0
  coeff4 : j.u * j.D - j.v * (j.u ^ 2 - j.w) + j.w * j.v + j.A * j.u = 0
  coeff3 : -j.v * (j.D + j.A) + j.w * (j.u ^ 2 - j.w) - j.u * j.B = 0

theorem checked_coefficients {j : Jet} {x : Coefficients}
    (c : Chart j) (h : Comparisons j x) : Lower j ∧ Higher j := by
  have lo : Lower j :=
    ⟨c.fifth, c.avoided, c.centered, c.active, (second_comparison h).1,
      (second_comparison h).2, c.phase, c.sign⟩
  exact ⟨lo, third_comparison h, fourth_comparison lo h, c.unit,
    c.coeff6, c.coeff5, c.coeff4, c.coeff3⟩

/-- Some rotation admits chart data satisfying the coefficient and mask equations. -/
@[expose] def HasCoefficients (p : Masks) : Prop :=
  ∃ (g : Spins) (j : Jet) (x : Coefficients),
    Chart j ∧ Comparisons j x ∧ Readback j (act g p)

theorem jet_of_coefficients {p : Masks} (h : HasCoefficients p) : HasJet p := by
  obtain ⟨g, j, x, c, e, r⟩ := h
  obtain ⟨lo, hi⟩ := checked_coefficients c e
  exact ⟨g, j, lo, hi, r⟩

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
