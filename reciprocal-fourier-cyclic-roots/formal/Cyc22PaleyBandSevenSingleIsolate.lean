module

public import Cyc22PaleyBandSevenSingleTable
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- The four low rows have no kernel on the actual distinct holes.
A cubic test isolates one coefficient with no division by a field sum. -/
theorem isolate {H : Keys} (hc : H.card = 4) (w : ↥H → F)
    (he : ∀ j : ℕ, j < 4 → (∑ t : ↥H, t.val^j*w t) = 0) (x : ↥H) : w x = 0 := by
  have h₃ : (H.erase x.val).card = 3 := by rw [Finset.card_erase_of_mem x.property,hc]
  obtain ⟨a,b,c,_,_,_,ht⟩ := Finset.card_eq_three.mp h₃
  have hne : x.val ∉ ({a,b,c}:Keys) := ht ▸ Finset.notMem_erase x.val H
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hne
  have hg : (∑ t : ↥H, (t.val-a)*(t.val-b)*(t.val-c)*w t) = 0 := by
    calc
      _ = (∑ t : ↥H, t.val^3*w t) - (a+b+c)*(∑ t : ↥H, t.val^2*w t)
          + (a*b+a*c+b*c)*(∑ t : ↥H, t.val^1*w t)
          - a*b*c*(∑ t : ↥H, t.val^0*w t) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by simp only [he 3 (by decide),he 2 (by decide),he 1 (by decide),
        he 0 (by decide),mul_zero,sub_zero,add_zero]
  rw [Finset.sum_eq_single x] at hg
  · exact (mul_eq_zero.mp hg).resolve_left
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne.1)
        (sub_ne_zero.mpr hne.2.1)) (sub_ne_zero.mpr hne.2.2))
  · intro t _ htx
    have hh : t.val ∈ H.erase x.val :=
      Finset.mem_erase.mpr ⟨fun h => htx (Subtype.ext h),t.property⟩
    rw [ht] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with e|e|e <;> rw [e] <;> simp
  · exact fun h => (h (Finset.mem_univ x)).elim

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
