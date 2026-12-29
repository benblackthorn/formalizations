module

public import Cyc22BalancedCommonShift

/-!
# Each unsuccessful primitive has an integral zero-mean correction
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A failed mass test supplies another seed. At no point is 11
inverted in F. -/
theorem Seed.again {c : Cut} {f : Tab} (h : Seed c f)
    (no : ¬ ∃ u : Tab, Lift c u) : ∃ g : Tab, Seed c g ∧ Step f g := by
  have hd (x : F) : (11 : ℤ) ∣ ∑ i : F, up f x i := by
    have hz : ((∑ i : F, up f x i : ℤ) : F) = 0 := by
      by_contra hn
      exact no ⟨up f, h.support.up, h.common h.step, h.short_up h.step, x, hn⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  choose b hb using hd
  let g : Tab := fun x i => up f x i - b x
  have v : Step f g := by
    intro x i
    unfold g
    rw [← h.step x i]
    ring
  refine ⟨g,h.next v ?_ ?_,v⟩
  · intro x hx i
    have hz : 11 * b x = 0 := by
      rw [← hb]
      exact Finset.sum_eq_zero fun j _ => h.support.up x hx j
    have he : b x = 0 := (mul_eq_zero.mp hz).resolve_left (by decide)
    unfold g
    rw [he, sub_zero, h.support.up x hx i]
  · intro x
    unfold g
    rw [Finset.sum_sub_distrib, hb]
    simp [ZMod.card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
