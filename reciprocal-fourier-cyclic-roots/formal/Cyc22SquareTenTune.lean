module

public import Cyc22DigitsLabelCentralFlatVector
public import Cyc22SquareTenSecant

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

variable {q : ℂ} {w : Frame.MapKey} {a b : Z} {n m : ℕ}

theorem Lead.constant (q : ℂ) (w : Frame.MapKey) (z : ℤ) :
    Lead q w (z:ℂ) 0 (z:Z) := by
  refine ⟨0,(z:Integral),by rw [map_intCast],?_⟩
  rw [map_intCast,map_intCast,pow_zero,mul_zero,add_zero,one_mul]

theorem Lead.sum {u : Z → ℂ} {v : Z → Z} (h : ∀ t, Lead q w (u t) n (v t))
    (S : Finset Z) : Lead q w (∑ t ∈ S, u t) n (∑ t ∈ S, v t) := by
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact ⟨0,0,by rw [map_zero],by simp⟩
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx,Finset.sum_insert hx]
      exact (h x).add ih

/-- Prescribed leading monomial for the linked value at every residue. -/
@[expose] def Tune (q : ℂ) (w : Frame.MapKey) (u : Ray11) (n : ℕ) (a : Z) :=
  ∀ t : Z, Lead q w (u t) n (a*t^n)

theorem tune0 (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (x : Z) :
    Tune q w (ray q w x) 0 1 := by
  intro t
  simpa only [ray,pow_zero,one_mul] using (packet hq w (x*t)).at0

theorem tune1 (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a x : Z) :
    Tune q w (span1 q w a x) 1 (wing1 a x) := by
  intro t
  rw [pow_one]
  exact (one hq w a x t).at1

theorem tune2 (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a b x : Z) :
    Tune q w (span2 q w a b x) 2 (wing2 a b x) :=
  fun t => (two hq w a b x t).at2

theorem tune3 (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a b c x : Z) :
    Tune q w (span3 q w a b c x) 3 (wing3 a b c x) :=
  fun t => (three hq w a b c x t).at3

/-- Power moment of the integer weights reduced modulo eleven. -/
@[expose] def digit (σ : Signs) (n : ℕ) : Z := ∑ t : Z, (σ t : Z) * t^n

/-- Signed pairing of two functions with the first argument reflected. -/
@[expose] noncomputable def scan (σ : Signs) (f g : Ray11) : ℂ :=
  ∑ t : Z, (σ t : ℂ) * (f (-t) * g t)

theorem tune_scan (σ : Signs) {f g : Ray11} (x : Tune q w f n a) (y : Tune q w g m b) :
    Lead q w (scan σ f g) (n+m) ((a*(-1)^n)*b * digit σ (n+m)) := by
  let D := a*(-1)^n*b
  have h (t : Z) : Lead q w ((σ t : ℂ) * (f (-t) * g t)) (n+m)
      (D * ((σ t : Z) * t^(n+m))) := by
    have r := (Lead.constant q w (σ t)).mul ((x (-t)).mul (y t))
    rw [zero_add] at r
    have e : (σ t : Z) * (a*(-t)^n * (b*t^m)) = D * ((σ t : Z) * t^(n+m)) := by
      unfold D
      rw [show (-t) = (-1:Z)*t by ring,mul_pow,pow_add]
      ring
    rw [e] at r
    exact r
  rw [scan,digit,Finset.mul_sum]
  exact Lead.sum h Finset.univ

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
