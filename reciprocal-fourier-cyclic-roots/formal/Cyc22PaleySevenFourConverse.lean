module

public import Cyc22PaleySevenFourCount
public import Cyc22PaleySevenFourSignal
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

variable (q : C22ProjectiveRoot) (k l z d : F)

theorem first_within : Within (outer k l) (firstWord q k l z d) := by
  intro x hx
  by_contra hn
  simp only [outer,arcs,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  apply hx
  simp only [firstWord,bead,fourPulse,SevenOne.point,Pi.add_apply,ite_eq_right hn.1,
      ite_eq_right hn.2.1,
    ite_eq_right hn.2.2.1,ite_eq_right hn.2.2.2,add_zero]

theorem middle_within : Within (SixField.inner k l) (middleWord q k l z d) := by
  intro x hx
  by_contra hn
  simp only [SixField.inner,arcs,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  apply hx
  simp only [middleWord,bead,fourPulse,SevenOne.point,Pi.add_apply,ite_eq_right hn.1,
      ite_eq_right hn.2.1,
    ite_eq_right hn.2.2,add_zero]

theorem centre_live {l : F} (hl : l ≠ 0) : middleWord q k l z d k ≠ 0 := by
  have hi (i : F) (hn : i ≠ 0) : k ≠ k+i*l := by
    intro e
    have hz : i*l = 0 := add_left_cancel (e.symm.trans (add_zero k).symm)
    exact mul_ne_zero hn hl hz
  simp only [middleWord,bead,fourPulse,SevenOne.point,Pi.add_apply,zero_mul,add_zero,
    ite_eq_right (hi 1 (by decide)),ite_eq_right (hi (-1) (by decide)),ite_true]
  rw [one_mul]
  exact capWave_ne q _

/-- A relation on the actual sites for every primitive q.
Both layers use the same phase and radius. -/
theorem synthesis : ExistsLaw q := by
  intro k z l d hl hd
  have hz : (∑ i : F, SixField.rotor q (l*d) i) = 0 := capWave_sum q (mul_ne_zero hl hd)
  refine ⟨firstWord q k l z d,middleWord q k l z d,
    first_within q k l z d,middle_within q k l z d,?_,?_,?_⟩
  · intro x hx
    rw [wide,arcs] at hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    rw [ft_add,Pi.add_apply,first_wave,middle_wave,← mul_add,
      first_identity _ hs,hz,mul_zero]
  · intro x hx
    rw [← small_read,arcs] at hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    rw [ft_sub,Pi.sub_apply,first_wave,middle_wave,← mul_sub,
      second_identity _ hs,hz,neg_zero,mul_zero]
  · exact fun h => centre_live q k z d hl (congrFun h.2 k)

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
