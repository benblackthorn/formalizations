module

public import Cyc22SquareTideRadix

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport hiding Code

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- A nonzero dilation factor in the key field. -/
abbrev Dial := {d : Key // d≠0}

/-- The affine map with multiplier d and translation zero. -/
@[expose] def dialAt (d : Dial) : Code := (0,d)
/-- Dilate both sets of a tile by the same nonzero factor. -/
@[expose] def wind (d : Dial) (P : Tile) : Tile :=
  (travel (dialAt d) P.1,travel (dialAt d) P.2)
/-- The orbit of a tile under all nonzero dilations. -/
@[expose] def wheelSet (P : Tile) : Finset Tile := Finset.univ.image (fun i : Dial => wind i P)

theorem wheel_read {P Q : Tile} :
    Q∈wheelSet P ↔ ∃ i : Dial,wind i P=Q := by
  simp only [wheelSet,Finset.mem_image,Finset.mem_univ,true_and]

/-- The identity dilation. -/
@[expose] def still : Dial := ⟨1,by decide⟩
/-- Multiply the two dilation factors. -/
@[expose] def link (a b : Dial) : Dial := ⟨a.val*b.val,mul_ne_zero a.property b.property⟩
/-- The inverse dilation. -/
@[expose] def rewind (a : Dial) : Dial := ⟨a.val⁻¹,inv_ne_zero a.property⟩

theorem still_identity (P : Tile) : wind still P=P := by
  have h (U : Finset Key) : travel (dialAt still) U=U := by
    have e : moveKey (dialAt still) = id := by
      funext i
      simp [moveKey,dialAt,still]
    simp [travel,e]
  exact Prod.ext (h P.1) (h P.2)

theorem wind_wind (a b : Dial) (P : Tile) :
    wind a (wind b P)=wind (link a b) P := by
  have h (U : Finset Key) :
      travel (dialAt a) (travel (dialAt b) U) = travel (dialAt (link a b)) U := by
    unfold travel
    rw [Finset.image_image]
    apply congrArg (fun g : Key → Key => U.image g)
    funext i
    simp [moveKey,dialAt,link,mul_assoc]
  exact Prod.ext (h P.1) (h P.2)

theorem cancel_wind (d : Dial) (P : Tile) :
    wind (rewind d) (wind d P)=P := by
  have h : link (rewind d) d=still := Subtype.ext (inv_mul_cancel₀ d.property)
  rw [wind_wind,h,still_identity]

theorem wheel_self (P : Tile) : P∈wheelSet P :=
  wheel_read.mpr ⟨still,still_identity P⟩

theorem wheel_reverse {P Q : Tile} (h : Q∈wheelSet P) : P∈wheelSet Q := by
  obtain ⟨i,rfl⟩ := wheel_read.mp h
  exact wheel_read.mpr ⟨rewind i,cancel_wind i P⟩

theorem wheel_chain {P Q R : Tile} (u : R∈wheelSet Q) (v : Q∈wheelSet P) :
    R∈wheelSet P := by
  obtain ⟨i,rfl⟩ := wheel_read.mp v
  obtain ⟨j,rfl⟩ := wheel_read.mp u
  exact wheel_read.mpr ⟨link j i,(wind_wind j i P).symm⟩

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
