module

public import Cyc22PaleyEightNoSpareTwoDivisor

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace TwoCut

open FiveCut FourCut

/-- Polynomial packet from the quartet and the pair with opposite poles. -/
abbrev script (x : Quartet) (h a b : F) :=
  termAt (datum (slots x)) (datum (pairWord h a b)) ((a+b)*mean (slots x))

theorem entry_rephased (x : Quartet) (h a b : F) :
    rephased x 0 (pairWord h a b) = Polynomial.C (span h a b)*script x h a b := by
  rw [rephased,sub_zero,pair_mass,balanced,pair_vand,script,termAt]
  ring

variable {x y : Quartet}

theorem encode_det (q : C22ProjectiveRoot) (i : Separated x) (h a b : F) :
    Enc q (detAt q x h a b * fee q x 0) (Polynomial.C (span h a b)*script x h a b) := by
  rw [← entry_rephased]
  exact complete_gate q i 0 _

/-- Product of the two centered wave factors at zero. -/
abbrev unitPrice (q : C22ProjectiveRoot) (x y : Quartet) :=
  fee q x 0 * fee q y 0

/-- Weighted product of the two determinant packets for one pairing. -/
abbrev single (x y : Quartet) (h a b c t : F) :=
  Polynomial.C (weightAt a b c t) * (script x h a b * script y h c t)

theorem encode_term (q : C22ProjectiveRoot) (i : Separated x) (j : Separated y)
    (h a b c t : F) :
    Enc q (unitPrice q x y * (detAt q x h a b * detAt q y h c t))
      (Polynomial.C (commonVand h a b c t) * single x y h a b c t) := by
  have z := (encode_det q i h a b).mul (encode_det q j h c t)
  have p : (detAt q x h a b * fee q x 0) * (detAt q y h c t * fee q y 0) =
      unitPrice q x y * (detAt q x h a b * detAt q y h c t) := by
    unfold unitPrice
    ring
  have r : (Polynomial.C (span h a b)*script x h a b) *
      (Polynomial.C (span h c t)*script y h c t) =
      Polynomial.C (commonVand h a b c t)*single x y h a b c t := by
    rw [single,mul_mul_mul_comm (Polynomial.C (span h a b)) (script x h a b)
      (Polynomial.C (span h c t)) (script y h c t),← map_mul,scalar_split,map_mul]
    ring
  rwa [p,r] at z

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
