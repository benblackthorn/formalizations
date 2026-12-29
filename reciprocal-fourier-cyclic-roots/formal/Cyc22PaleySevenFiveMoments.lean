module

public import Cyc22PaleySevenFiveNecessary

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Raw exponent moments (not divided by factorials). Multiplication
is the binomial convolution inherited from adding exponents. -/
structure Pulse where
  /-- Field value at each nonnegative index of the pulse. -/
  read : ℕ → F

namespace Pulse

instance : Zero Pulse := ⟨⟨fun _ => 0⟩⟩
instance : Add Pulse := ⟨fun x y => ⟨fun n => x.read n + y.read n⟩⟩
instance : Sub Pulse := ⟨fun x y => ⟨fun n => x.read n - y.read n⟩⟩
instance : Neg Pulse := ⟨fun x => ⟨fun n => -x.read n⟩⟩
instance : Mul Pulse := ⟨fun x y => ⟨fun n =>
  ∑ i ∈ Finset.range (n+1), x.read i * y.read (n-i) * n.choose i⟩⟩

theorem add (x y : Pulse) (n : ℕ) :
    (x+y).read n = x.read n + y.read n := rfl
theorem sub (x y : Pulse) (n : ℕ) :
    (x-y).read n = x.read n - y.read n := rfl
theorem neg (x : Pulse) (n : ℕ) :
    (-x).read n = -x.read n := rfl
theorem zero (n : ℕ) : (0 : Pulse).read n = 0 := rfl
theorem mul (x y : Pulse) (n : ℕ) :
    (x*y).read n = ∑ i ∈ Finset.range (n+1), x.read i * y.read (n-i) * n.choose i := rfl

end Pulse

/-- Power sequence of the specified field element. -/
abbrev point (t : F) : Pulse := ⟨fun n => t^n⟩
/-- Power sequence weighted by the supplied moment data. -/
abbrev totals (P : ℕ → F) (t : F) : Pulse := ⟨fun n => t^n * P n⟩
/-- Nth power sum over the major residue set. -/
abbrev powers (R : Keys) (n : ℕ) := ∑ x ∈ R, x^n

/-- Filter assembled from power sequences and weighted moment sequences. -/
abbrev winding (P : ℕ → F) :=
  weave (point 0 + point 0) (totals P 1) (totals P (-1)) (totals P 2)
    (totals P (-2)) (point (P 1))

theorem point_read (t : F) (n : ℕ) : (point t).read n = t^n := rfl
theorem totals_read (P : ℕ → F) (t : F) (n : ℕ) :
    (totals P t).read n = t^n * P n := rfl

theorem moment_zero {R : Keys} (hr : R.card = 5) : powers R 0 = 5 := by
  simp [powers,hr]
theorem moment_one (R : Keys) : powers R 1 = ∑ x ∈ R, x := by simp [powers]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
