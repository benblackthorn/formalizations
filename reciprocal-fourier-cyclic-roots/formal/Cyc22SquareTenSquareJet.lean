module

public import Cyc22SquareTenTune

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound (wave)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_order wave_pow)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 series_pow integral_divisor phi B)
open Polynomial
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {f g u v : Ray11}
  {a b c d : Z} {i j r s : ℕ}

/-- Parity-dependent sign change of a coefficient. -/
@[expose] def flip (a : Z) (n : ℕ) := a * (-1)^n

theorem flip_ne (ha : a ≠ 0) (n : ℕ) : flip a n ≠ 0 :=
  mul_ne_zero ha (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Lead.regrade {x : ℂ} (h : Lead q w x i a) (e : i = j) : Lead q w x j a :=
  e ▸ h

theorem single_zero (hq : IsPrimitiveRoot q 22) (z : scan σ f u = 0)
    (t : Tune q w f i a) (p : Tune q w u r c) (ha : a ≠ 0) (hc : c ≠ 0)
    (lt : i+r < 10) : digit σ (i+r) = 0 :=
  (mul_eq_zero.mp ((tune_scan σ t p).vanish hq lt z)).resolve_left
    (mul_ne_zero (flip_ne ha i) hc)

/-- Vanishing of the two by two signed scan determinant. -/
@[expose] def SquareZero (σ : Signs) (f g u v : Ray11) : Prop :=
  scan σ f u * scan σ g v - scan σ f v * scan σ g u = 0

/-- The same four arm factors occur in the two signed products. -/
theorem square_zero (hq : IsPrimitiveRoot q 22) (z : SquareZero σ f g u v)
    (t : Tune q w f i a) (p : Tune q w g j b) (h : Tune q w u r c) (l : Tune q w v s d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (lt : (i+r)+(j+s) < 10) :
    digit σ (i+r) * digit σ (j+s) = digit σ (i+s) * digit σ (j+r) := by
  have x := (tune_scan σ t h).mul (tune_scan σ p l)
  have y := ((tune_scan σ t l).mul (tune_scan σ p h)).regrade
    (show (i+s)+(j+r) = (i+r)+(j+s) by omega)
  have hit := (x.sub y).vanish hq lt z
  have e : flip a i * flip b j * c * d *
      (digit σ (i+r) * digit σ (j+s) - digit σ (i+s) * digit σ (j+r)) = 0 := by
    exact (by ring : flip a i * flip b j * c * d *
      (digit σ (i+r) * digit σ (j+s) - digit σ (i+s) * digit σ (j+r)) =
        flip a i*c*digit σ (i+r) * (flip b j*d*digit σ (j+s)) -
        flip a i*d*digit σ (i+s) * (flip b j*c*digit σ (j+r))).trans hit
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (flip_ne ha i) (flip_ne hb j)) hc) hd))

theorem wing1_ne {x a : Z} (xa : x ≠ a) : wing1 a x ≠ 0 :=
  mul_ne_zero (by decide : (30:Z) ≠ 0) (sub_ne_zero.mpr xa)

theorem wing2_ne {x a b : Z} (ba : b ≠ a) (xa : x ≠ a) (xb : x ≠ b) :
    wing2 a b x ≠ 0 := by
  simp only [wing2,ne_eq,mul_eq_zero,sub_eq_zero]
  have unit : (450 : Z) ≠ 0 := by decide
  simp [unit,ba,xa,xb]

theorem wing3_ne {x a b c : Z} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) : wing3 a b c x ≠ 0 := by
  have unit : (4500 : Z) ≠ 0 := by decide
  simp [wing3,mul_eq_zero,sub_eq_zero,unit,ba,ca,cb,xa,xb,xc]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
