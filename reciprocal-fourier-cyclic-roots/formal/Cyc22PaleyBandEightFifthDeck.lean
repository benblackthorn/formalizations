module

import Cyc22EraseSplitPower
public import Cyc22PaleyBandEightFifthNodal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming fermat → power_eleven

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial

theorem field_scalar :
    ∃ u : F, u ≠ 0 ∧ fieldPoly = C u * marker Finset.univ := by
  have hd : marker Finset.univ ∣ fieldPoly := by
    apply marker_divides
    intro t _
    rw [fieldPoly,eval_sub,eval_pow,eval_X,power_eleven,sub_self]
  obtain ⟨A,hA⟩ := hd
  have hn : A ≠ 0 := fun h => field_live (by rw [hA,h,mul_zero])
  have he := field_degree
  rw [hA,natDegree_mul (marker_live _) hn,marker_card,Finset.card_univ,ZMod.card] at he
  have hc := eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)
  refine ⟨A.coeff 0,?_,?_⟩
  · intro hz
    apply hn
    exact hc.trans (by rw [hz,map_zero])
  · rw [hA,mul_comm (C _),← hc]

theorem field_divides {W : F[X]} (h : ∀ t : F, W.eval t = 0) : fieldPoly ∣ W := by
  obtain ⟨u,hu,he⟩ := field_scalar
  obtain ⟨V,hv⟩ := marker_divides (S := Finset.univ) (fun t _ => h t)
  refine ⟨C u⁻¹ * V,?_⟩
  rw [he,hv]
  calc
    _ = C (u*u⁻¹) * (marker Finset.univ * V) := by rw [mul_inv_cancel₀ hu,map_one,one_mul]
    _ = _ := by rw [map_mul]; ring

/-- Complement of the two triples of sites. -/
@[expose] def large (h n : Three) := (h.sites ∪ n.sites)ᶜ

theorem large_card {h n : Three} (hd : Disjoint h.sites n.sites) :
    (large h n).card = 5 := by
  rw [large,Finset.card_compl,ZMod.card,Finset.card_union_of_disjoint hd,h.card,n.card]

theorem deck {h n : Three} (hd : Disjoint h.sites n.sites) :
    ∃ u : F, u ≠ 0 ∧ fieldPoly =
      C u * marker h.sites * marker n.sites * marker (large h n) := by
  obtain ⟨u,hu,he⟩ := field_scalar
  have ha : marker Finset.univ =
      marker h.sites * marker n.sites * marker (large h n) := by
    rw [marker,marker,marker,marker,large,← Finset.prod_union hd,
      Finset.prod_mul_prod_compl]
  exact ⟨u,hu,by rw [he,ha]; ring⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
