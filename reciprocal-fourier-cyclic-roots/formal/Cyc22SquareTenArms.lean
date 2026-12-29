module

public import Cyc22SquareTenBracket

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
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {S : Finset Z} {f g u v : Ray11}
  {a b c x : Z}

/-- Positive-order secants, all constant terms removed. -/
inductive Diff (q : ℂ) (w : Frame.MapKey) (S : Finset Z) : Ray11 → Prop
  | edge {a b : Z} (ha : a ∈ S) (hb : b ∈ S) : Diff q w S (span1 q w a b)
  | sub {f g : Ray11} (hf : Diff q w S f) (hg : Diff q w S g) :
      Diff q w S (fun t => f t - g t)
  | mul {f : Ray11} (r : ℂ) (hf : Diff q w S f) : Diff q w S (fun t => r*f t)

/-- A full arm can include the pivot row as well. -/
inductive Arm (q : ℂ) (w : Frame.MapKey) (S : Finset Z) : Ray11 → Prop
  | point {a : Z} (ha : a ∈ S) : Arm q w S (ray q w a)
  | sub {f g : Ray11} (hf : Arm q w S f) (hg : Arm q w S g) :
      Arm q w S (fun t => f t - g t)
  | mul {f : Ray11} (r : ℂ) (hf : Arm q w S f) : Arm q w S (fun t => r*f t)

theorem Diff.arm (hf : Diff q w S f) : Arm q w S f := by
  induction hf with
  | edge a b => exact .sub (.point b) (.point a)
  | sub _ _ x y => exact .sub x y
  | mul m _ x => exact .mul m x

theorem second (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) :
    Diff q w S (span2 q w a b x) :=
  .sub (.mul (dist b a : ℂ) (.edge ha hx)) (.mul (dist x a : ℂ) (.edge ha hb))

theorem third (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hx : x ∈ S) :
    Diff q w S (span3 q w a b c x) :=
  .sub (.mul (cross c a b : ℂ) (second ha hb hx)) (.mul (cross x a b : ℂ) (second ha hb hc))

theorem scan_subL (σ : Signs) (f g u : Ray11) :
    scan σ (fun t => f t-g t) u = scan σ f u - scan σ g u := by
  simp only [scan,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem scan_subR (σ : Signs) (f u v : Ray11) :
    scan σ f (fun t => u t-v t) = scan σ f u - scan σ f v := by
  simp only [scan,mul_sub,Finset.sum_sub_distrib]

theorem scan_mulL (σ : Signs) (f u : Ray11) (m : ℂ) :
    scan σ (fun t => m*f t) u = m * scan σ f u := by
  rw [scan,scan,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem scan_mulR (σ : Signs) (f u : Ray11) (m : ℂ) :
    scan σ f (fun t => m*u t) = m * scan σ f u := by
  rw [scan,scan,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
