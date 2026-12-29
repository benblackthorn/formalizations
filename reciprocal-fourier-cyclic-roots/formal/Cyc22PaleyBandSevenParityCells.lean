module

public import Cyc22PaleyBandSevenParityField
public import Cyc22SquareKeys
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X)

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem wave_mul_pow (w : Wave K) (l : F) (m : ℕ) :
    w.cell l ^ m = w.cell (l * (m : F)) := by rw [mul_comm,wave_scale]

theorem binary_neg (x : K) : -x = x := (eq_neg_of_add_eq_zero_left (twice_zero x)).symm

theorem residue_cast (i : Fin 22) :
    c22ActualSiteResidue i = (i.val : F) := by
  apply ZMod.val_injective 11
  rw [c22ActualSiteResidue_val,ZMod.val_natCast]

theorem no_repeat {U : Shore} (h : doubles U = 0) :
    (U.image c22ActualSiteResidue).card = U.card ∧ Set.InjOn c22ActualSiteResidue U := by
  have he := key_sizes U
  rw [key_union,h,add_zero] at he
  exact ⟨he,Finset.card_image_iff.mp he⟩

/-- The unreduced integral polynomial retains the original sign and
ordered labels. Only at evaluation may exponents be folded. -/
@[expose] def cellPoly (i j : Fin 22) : Polynomial ℤ :=
  (-Polynomial.X)^(i.val*j.val)

theorem at_original (q : C22ProjectiveRoot) (i j : Fin 22) :
    atValue (c22ActualCRTPrimeRoot q) (cellPoly i j) = q.val^(i.val*j.val) := by
  have h := c22ActualPositiveEntry_crt q 1 1
  simp only [c22ActualSiteResidue_val] at h
  change q.val ^ (1 : ℕ) = (-1 : ℂ) ^ (1 : ℕ) * c22ActualCRTPrimeRoot q ^ (1 : ℕ) at h
  have hn : -c22ActualCRTPrimeRoot q = q.val := by
    simpa only [pow_one, neg_one_mul] using h.symm
  rw [cellPoly, map_pow, map_neg, atValue_X, hn]

theorem at_binary (w : Wave K) (l : F) (i j : Fin 22) :
    atValue (w.cell l) (cellPoly i j) =
      w.cell (l*c22ActualSiteResidue i*c22ActualSiteResidue j) := by
  rw [cellPoly,map_pow,map_neg,atValue_X,binary_neg,wave_mul_pow,residue_cast,
    residue_cast,Nat.cast_mul,mul_assoc]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
