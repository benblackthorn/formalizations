module

import Cyc22TwelveSingleFlip
public import Cyc22TwelveSingleSevenCentre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! A fixed parity includes at most five ordinary slots and at most the one marked exception. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

theorem same_bound {s : K → ℂ} {k : K} {a : ℂ} (h : GoodSign s k a)
    (b : ℂ) (M : Finset K) (hm : ∀ v ∈ M, v ≠ 0 ∧ s v = b) : M.card ≤ 6 := by
  by_contra hsize
  let T := M \ {-k}
  have ht : 5 < T.card := by
    have hcut := Finset.le_card_sdiff {-k} M
    rw [Finset.card_singleton] at hcut
    dsimp only [T]
    omega
  have atKey (v : K) (hv : v ∈ T) : v ≠ -k ∧ a * chi (v+k) = b := by
    obtain ⟨h₀,h₁⟩ := Finset.mem_sdiff.mp hv
    have hn : v ≠ -k := fun e => h₁ (Finset.mem_singleton.mpr e)
    exact ⟨hn, (h.2 v (hm v h₀).1 hn).symm.trans (hm v h₀).2⟩
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (lt_trans (by decide : 0 < 5) ht)
  let P := (X+C k)^5 - C ((u+k)^5)
  have hd : P.natDegree = 5 := by
    rw [show P = (X+C k)^5 - C ((u+k)^5) from rfl,
      natDegree_sub_C, natDegree_pow, natDegree_X_add_C]
  have hz : P = 0 := by
    refine P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' T ?_ (by rw [hd]; exact ht)
    intro v hv
    have hc := mul_left_cancel₀ (sign_nonzero h.1) ((atKey v hv).2.trans (atKey u hu).2.symm)
    dsimp only [P]
    rw [eval_sub, eval_pow, eval_add, eval_X, eval_C, eval_C,
      fifth_of_chi (shifted_ne (atKey v hv).1) hc, sub_self]
  rw [hz,natDegree_zero] at hd
  omega

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
