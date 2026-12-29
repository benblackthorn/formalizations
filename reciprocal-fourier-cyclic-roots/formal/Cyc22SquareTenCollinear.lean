module

public import Cyc22SquareTenSpan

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

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {H Y : Finset Z}
  {f g u v : Ray11} {d e : Z}

theorem Flat.single (test : Flat q w σ H Y) (D : Diff q w H f) (U : Arm q w Y u) :
    scan σ f u = 0 := by
  have all : ∀ y ∈ Y, 1*scan σ f (ray q w y) - 0*scan σ f (ray q w y) = 0 := by
    intro y hy
    obtain ⟨k,hk⟩ := test y hy
    have a := on_diff D σ (ray q w y) (ray q w y) (a:=1) (b:=0) (k:=k)
      (fun h hh => by simpa only [cell,one_mul,zero_mul,add_zero] using hk h hh)
    simpa only [zero_mul,add_zero,sub_zero] using a
  simpa only [one_mul,zero_mul,sub_zero] using on_arm U σ f f all

theorem cancel_minor {a b x y z t : ℂ} (act : a ≠ 0 ∨ b ≠ 0)
    (i : a*x + b*y = 0) (j : a*z + b*t = 0) : x*t-y*z = 0 := by
  rcases act with ha|hb
  · refine (mul_eq_zero.mp (show a*(x*t-y*z) = 0 from ?_)).resolve_left ha
    rw [show a*(x*t-y*z) = (a*x+b*y)*t-(a*z+b*t)*y by ring,i,j]
    ring
  · refine (mul_eq_zero.mp (show b*(x*t-y*z) = 0 from ?_)).resolve_left hb
    rw [show b*(x*t-y*z) = (a*z+b*t)*x-(a*x+b*y)*z by ring,i,j]
    ring

theorem Line.base (test : Line q w σ H Y) (D : Diff q w H f) (E : Diff q w H g)
    {y z : Z} (hy : y ∈ Y) (hz : z ∈ Y) :
    SquareZero σ f g (ray q w y) (ray q w z) := by
  by_cases h : y = z
  · subst z
    exact sub_self _
  obtain ⟨a,b,k,act,L⟩ := test y hy z hz h
  exact cancel_minor act (on_diff D σ (ray q w y) (ray q w z) (k:=k) L)
    (on_diff E σ (ray q w y) (ray q w z) (k:=k) L)

theorem Line.square (test : Line q w σ H Y) (D : Diff q w H f) (E : Diff q w H g)
    (U : Arm q w Y u) (V : Arm q w Y v) :
    SquareZero σ f g u v := by
  have t := on_arm V σ g f (a:=scan σ f u) (b:=scan σ g u)
  refine Eq.trans (show scan σ f u * scan σ g v - scan σ f v * scan σ g u =
    scan σ f u * scan σ g v - scan σ g u * scan σ f v by ring) (t ?_)
  intro z hz
  refine Eq.trans (show scan σ f u * scan σ g (ray q w z) -
        scan σ g u * scan σ f (ray q w z) =
      scan σ g (ray q w z) * scan σ f u - scan σ f (ray q w z) * scan σ g u by ring)
    (on_arm U σ f g ?_)
  intro y hy
  refine Eq.trans ?_ (test.base D E hy hz)
  ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
