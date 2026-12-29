module

import RFT31SpecReadback
public import RFT31T39ReaderShift
public import RFT31T39WordGeometry
public import RFT31T39Readback
public import RFT31MotionScheme
public import RFT31CyclicMates

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
  renaming unit_ne → unitOrigin
open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre renaming p17_cube → cubed

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre NinthRoster.NinthFibre
open NinthRoster.RigidTrace NinthRoster.LaurentImages T39Parity T39Channels T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

theorem rowWeights (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (v : Word) : energy v ξ ω = weights ω (row v ξ) := by
  funext k
  exact (T39Graph.readback v hξ hω k).symm.trans
    (profile_transform hω (row v ξ) k).symm

theorem movedFull (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (hg : Valid g) (b : Bool) : full ω (energy (act g (key 9) b) ξ ω) := by
  rw [rowWeights hξ hω,moveSource hξ hg]
  have hu := cubed (phasePrimitive hξ hg)
  exact fullAction hω _ _ _ (unitOrigin (sourceNorm hu _) _) (actualThirdProfile hω hu _)

theorem rowTorsion (hξ : IsPrimitiveRoot ξ 9) (v : Word) (j : Time) :
    IsOfFinOrder (row v ξ j) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨9,by decide,?_⟩
  rw [row,CongruenceTorus.pow_flip,hξ.pow_eq_one,one_pow]

/-- The row b uses the individual energy of the other shore. -/
theorem movedFixed (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (hg : Valid g) (b : Bool) : fixedRow (act g (key 9)) b ξ ω := by
  have hm := samePartner hξ hg b
  have hf := movedFull hξ hω hg (!b)
  have he := mate_iff hω hm (congrFun (rowWeights hξ hω (act g (key 9) (!b))).symm)
  exact ⟨by simp [row],rowTorsion hξ _,⟨hm,rowTorsion hξ _⟩,hf,he,finite_mates hf he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
