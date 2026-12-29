module

public import Cyc22PaleyFiveOrders

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Five distinct physical column residues translated to 0,x,y,u,v. -/
structure FiveSites (x y u v : F) : Prop where
  first : ReverseAxes x y u
  second : ReverseAxes x y v
  uv : u ≠ v

/-- The two negative signs are at u,v. The exponent l may be zero:
the fourth majority residue need not avoid the minority site. -/
@[expose] def fivePatch {R : Type*} [AddCommGroup R] (f : F → R)
    (l x y u v a b c : F) : R :=
  (altPatch f (l*x) y u v a b c - altPatch f 0 y u v a b c) -
  (altPatch f (l*y) x u v a b c - altPatch f 0 x u v a b c) -
  (altPatch f (l*u) x y v a b c + altPatch f 0 x y v a b c) +
  (altPatch f (l*v) x y u a b c + altPatch f 0 x y u a b c)

variable {q : C22ProjectiveRoot} {l x y u v a b c : F}

theorem five_degree (l x y u v a b c : F) :
    (fivePatch phasePower l x y u v a b c).natDegree ≤ 10 := by
  unfold fivePatch
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      all_goals
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (alt_degree _ _ _ _ _ _ _) (alt_degree _ _ _ _ _ _ _))
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (alt_degree _ _ _ _ _ _ _) (alt_degree _ _ _ _ _ _ _))
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (alt_degree _ _ _ _ _ _ _) (alt_degree _ _ _ _ _ _ _))

/-- Reducing exponents occurs only at the root. The value at 1
rules out a nonzero multiple of the cyclotomic polynomial. -/
theorem five_moment (h : fivePatch (capWave q) l x y u v a b c = 0) (n : ℕ) :
    fivePatch (fun t => t^n) l x y u v a b c = 0 := by
  have hz : fivePatch phasePower l x y u v a b c = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      (five_degree _ _ _ _ _ _ _ _)
    · simpa only [fivePatch,altPatch,cubePatch,phasePower,map_sub,map_add,
        map_pow,atValue_X,capWave] using h
    · simp [fivePatch,altPatch,cubePatch,phasePower,atValue_X]
  have hf := congrArg (momentMap n) hz
  simpa only [fivePatch,altPatch,cubePatch,phasePower,map_sub,map_add,map_zero,
    moment_monomial] using hf

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
