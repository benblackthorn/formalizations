module

public import Cyc22SquareTenMinors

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

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {H Y : Finset Z} {d e : Z}

/-- Residual in the second-order moment recurrence with roots d and e. -/
@[expose] def stop (σ : Signs) (d e : Z) (n : ℕ) : Z :=
  digit σ (n+2) - (d+e)*digit σ (n+1) + d*e*digit σ n

/-- Zero recurrence residuals starting at orders one, two and three. -/
@[expose] def Stops (σ : Signs) (d e : Z) : Prop :=
  stop σ d e 1 = 0 ∧ stop σ d e 2 = 0 ∧ stop σ d e 3 = 0

theorem recurrence {x y z : Z} (de : d ≠ e)
    (hit : (e-d)*z - (e^2-d^2)*y + (d*e^2-e*d^2)*x = 0) :
    z-(d+e)*y+d*e*x = 0 := by
  refine (mul_eq_zero.mp (show (e-d)*(z-(d+e)*y+d*e*x)=0 from ?_)).resolve_left
    (sub_ne_zero.mpr de.symm)
  exact (show (e-d)*(z-(d+e)*y+d*e*x) =
    (e-d)*z - (e^2-d^2)*y + (d*e^2-e*d^2)*x by ring).trans hit

theorem last_stop {x y z t : Z} (de : d ≠ e)
    (i : (e-d)*z - (e^2-d^2)*y + (d*e^2-e*d^2)*x = 0)
    (j : (e-d)*t - (e^3-d^3)*y + (d*e^3-e*d^3)*x = 0) :
    t-(d+e)*z+d*e*y = 0 := by
  refine (mul_eq_zero.mp (show (e-d)*(t-(d+e)*z+d*e*y)=0 from ?_)).resolve_left
    (sub_ne_zero.mpr de.symm)
  rw [show (e-d)*(t-(d+e)*z+d*e*y) =
    ((e-d)*t - (e^3-d^3)*y + (d*e^3-e*d^3)*x) -
      (d+e)*((e-d)*z - (e^2-d^2)*y + (d*e^2-e*d^2)*x) by ring,j,i,mul_zero,sub_zero]

theorem Holes.moments (test : Holes q w σ H Y d e) (hq : IsPrimitiveRoot q 22)
    (de : d ≠ e) (size : H.card=4) (len : Y.card=3) : Stops σ d e := by
  obtain ⟨a,b,c,l,ab,ac,al,bc,bl,cl,rfl⟩ := Finset.card_eq_four.mp size
  obtain ⟨y,z,t,yz,yt,zt,rfl⟩ := Finset.card_eq_three.mp len
  have ha : a ∈ ({a,b,c,l} : Finset Z) := by simp
  have hb : b ∈ ({a,b,c,l} : Finset Z) := by simp
  have hc : c ∈ ({a,b,c,l} : Finset Z) := by simp
  have hl : l ∈ ({a,b,c,l} : Finset Z) := by simp
  have hy : y ∈ ({y,z,t} : Finset Z) := by simp
  have hz : z ∈ ({y,z,t} : Finset Z) := by simp
  have ht : t ∈ ({y,z,t} : Finset Z) := by simp
  have n := wing1_ne ab.symm
  have m := wing2_ne ab.symm ac.symm bc.symm
  have k := wing3_ne ab.symm ac.symm bc.symm al.symm bl.symm cl.symm
  have p := wing1_ne yz.symm
  have r := wing2_ne yz.symm yt.symm zt.symm
  have i := triple_zero hq (test.triple (.point ha) (Diff.edge ha hb).arm
      (second ha hb hc).arm (.edge hy hz))
    (tune0 hq w a) (tune1 hq w a b) (tune2 hq w a b c) (tune1 hq w y z)
    one_ne_zero n m p (by decide)
  have j := triple_zero hq (test.triple (.point ha) (Diff.edge ha hb).arm
      (second ha hb hc).arm (second hy hz ht))
    (tune0 hq w a) (tune1 hq w a b) (tune2 hq w a b c) (tune2 hq w y z t)
    one_ne_zero n m r (by decide)
  have s := triple_zero hq (test.triple (.point ha) (Diff.edge ha hb).arm
      (third ha hb hc hl).arm (second hy hz ht))
    (tune0 hq w a) (tune1 hq w a b) (tune3 hq w a b c l) (tune2 hq w y z t)
    one_ne_zero n k r (by decide)
  exact ⟨recurrence de i,recurrence de j,last_stop de j s⟩

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
