module

public import Cyc22PaleyPowerLadder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Rows t,u,v versus translated rows r,s,w. Keeping the six inputs
separate avoids expanding powers of translates until after summation. -/
@[expose] def mixedStencil {R : Type*} [AddCommGroup R] (f : F → R)
    (t u v r s w i j : F) : R :=
  (f (i*t+j*s) - f (i*t+j*w)) + (f (i*u+j*w) - f (i*u+j*r)) +
    (f (i*v+j*r) - f (i*v+j*s))

/-- Signed summation in each of the two arguments. -/
@[expose] def signPair {R : Type*} [AddCommGroup R] (P N : Keys) (f : F → F → R) : R :=
  signSum P N fun i => signSum P N (f i)

theorem pair_plus {R : Type*} [AddCommGroup R] (P N : Keys) (f g : F → F → R) :
    signPair P N (fun i j => f i j + g i j) = signPair P N f + signPair P N g := by
  have h (a b : F → R) : signSum P N (fun i => a i + b i) = signSum P N a + signSum P N b := by
    rw [signSum,signSum,signSum,Finset.sum_add_distrib,Finset.sum_add_distrib,add_sub_add_comm]
  unfold signPair
  simp only [h]

theorem pair_minus {R : Type*} [AddCommGroup R] (P N : Keys) (f g : F → F → R) :
    signPair P N (fun i j => f i j - g i j) = signPair P N f - signPair P N g := by
  have h (a b : F → R) : signSum P N (fun i => a i - b i) = signSum P N a - signSum P N b := by
    rw [signSum,signSum,signSum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_sub_sub_comm]
  unfold signPair
  simp only [h]

theorem signPair_sep {R : Type*} [CommRing R] (P N : Keys) (a b : F → R) :
    signPair P N (fun i j => a i * b j) = signSum P N a * signSum P N b := by
  have h (i : F) :
      signSum P N (fun j => a i * b j) = a i * signSum P N b := by
    rw [signSum,signSum,mul_sub,Finset.mul_sum,Finset.mul_sum]
  have h' (z : R) : signSum P N (fun i => a i * z) = signSum P N a * z := by
    rw [signSum,signSum,sub_mul,Finset.sum_mul,Finset.sum_mul]
  simp only [signPair,h,h']

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
