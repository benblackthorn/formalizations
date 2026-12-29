module

public import Cyc22PaleyCentredPowers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Erase

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Successive positive moments through degree five have the prescribed common ratio. -/
abbrev Geometric (P : Keys) (c : F) : Prop :=
  ∀ k : ℕ, k < 4 → unsignedPower P (k+2) = c * unsignedPower P (k+1)

/-- Monomial weighted by the product of the variable and its displacement. -/
@[expose] def weightedTerm (c : F) (k : ℕ) (x : F) : F :=
  x*(x-c)*x^k

theorem erased_weight {P : Keys} {c : F} (h : Geometric P c) (hc : c ∈ P)
    {k : ℕ} (hk : k < 4) :
    (∑ i ∈ P.erase c, weightedTerm c k i) = 0 := by
  have hs := h k hk
  rw [← sub_eq_zero,unsignedPower,unsignedPower,Finset.mul_sum,← Finset.sum_sub_distrib] at hs
  have hw (i : F) : weightedTerm c k i = i^(k+2)-c*i^(k+1) := by
    rw [weightedTerm,pow_succ,pow_succ]
    ring
  have he : (∑ i ∈ P, weightedTerm c k i) = 0 := by simpa only [hw] using hs
  have ht : weightedTerm c k c = 0 := by rw [weightedTerm,sub_self,mul_zero,zero_mul]
  rwa [← Finset.add_sum_erase _ _ hc,ht,zero_add] at he

/-- The cubic (Z−y)(Z−z)(Z−w) isolates the untouched site x. -/
theorem isolate_weight {D : Keys} (f : F → F) (h : ∀ k : ℕ, k < 4 →
    (∑ i ∈ D, f i * i^k) = 0) {x y z w : F}
    (e : D = {x,y,z,w}) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) : f x = 0 := by
  have hx : x ∉ ({y,z,w} : Keys) := by simp [hxy,hxz,hxw]
  have hy : y ∉ ({z,w} : Keys) := by simp [hyz,hyw]
  have hz : z ∉ ({w} : Keys) := by simp [hzw]
  let m (k : ℕ) := f x*x^k + (f y*y^k + (f z*z^k + f w*w^k))
  have hm (k : ℕ) (hk : k < 4) : m k = 0 := by
    simpa only [e,Finset.sum_insert hx,Finset.sum_insert hy,
      Finset.sum_insert hz,Finset.sum_singleton,m] using h k hk
  have he : f x * ((x-y)*(x-z)*(x-w)) = 0 := by
    rw [show f x * ((x-y)*(x-z)*(x-w)) =
      m 3 - (y+z+w)*m 2 + (y*z+y*w+z*w)*m 1 - y*z*w*m 0 by dsimp only [m]; ring,
      hm 3 (by decide),hm 2 (by decide),hm 1 (by decide),hm 0 (by decide)]
    ring
  exact (mul_eq_zero.mp he).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hxw))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
