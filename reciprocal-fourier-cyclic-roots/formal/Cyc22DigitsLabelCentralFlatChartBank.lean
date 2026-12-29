module

public import Cyc22DigitsLabelCentralFlatGenericBank
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Chart bank enlarged by the special four-point and punctured sets. -/
abbrev chartBank : Finset Keys :=
  insert symmetricFour (insert punctured (insert reflectedPuncture genericBank))

theorem fixed_no_orbit : ¬SameOrbit symmetricFour punctured := by
  rintro (e|e)
  · exact puncture_distinct (e.symm.trans (symmetric_fixed.symm.trans (congrArg reflected e)))
  · have h := congrArg reflected e
    rw [symmetric_fixed,reflected_twice] at h
    exact puncture_distinct (h.symm.trans e)

theorem chart_members {C : Keys} : C ∈ chartBank ↔ Eligible C := by
  rw [chartBank,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,generic_members]
  unfold Eligible SameOrbit
  change _ ↔ GenericChart C ∨ C = symmetricFour ∨ C = punctured ∨ C = reflectedPuncture
  constructor
  · rintro (h|h|h|h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl h
  · rintro (h|h|h|h)
    · exact .inr (.inr (.inr h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

theorem chart_distinct :
    symmetricFour ∉ insert punctured (insert reflectedPuncture genericBank) ∧
    punctured ∉ insert reflectedPuncture genericBank ∧ reflectedPuncture ∉ genericBank := by
  simp only [Finset.mem_insert,generic_members,not_or]
  exact ⟨⟨fun e => fixed_no_orbit (.inl e),fun e => fixed_no_orbit (.inr e),
    fun h => h.not_fixed rfl⟩,⟨puncture_distinct,fun h => h.no_orbit (.inl rfl)⟩,
    fun h => h.no_orbit (.inr rfl)⟩

theorem chart_bound {C : Keys} (h : C ∈ chartBank) : InBand 1 0 C := by
  rcases chart_members.mp h with ⟨i,hi⟩|e|e
  · rcases hi with he|he
    · rw [he]
      exact stem_band i
    · rw [he]
      exact reflect_band (stem_band i)
  · rw [e]
    exact symmetric_band
  · rcases e with he|he
    · rw [he]
      exact punctured_band
    · rw [he]
      exact reflected_band

/-- All-live supplement is paid on the same ordered label as
the marginal. Its gate is supplied by physical readback below. -/
theorem tariff_sum (g : Keys → ℤ) (f : ℕ × ℕ → ℤ) (w : ℤ)
    (h : ∀ C, GenericChart C → g C = f (0,0) + w)
    (hs : g symmetricFour = (f (0,0) + w) + (f (0,0) + w))
    (hp : g punctured = 3*f (0,0) + 3*f (1,0))
    (hr : g reflectedPuncture = 6*f (2,1)) :
    (∑ C ∈ chartBank, g C) =
      17*f (0,0) + 3*f (1,0) + 6*f (2,1) + 14*w := by
  have he : ∀ C ∈ genericBank, g C = f (0,0) + w := fun C hc => h C (generic_members.mp hc)
  rw [chartBank,Finset.sum_insert chart_distinct.1,Finset.sum_insert chart_distinct.2.1,
    Finset.sum_insert chart_distinct.2.2,hs,hp,hr,Finset.sum_congr rfl he,
    Finset.sum_const,generic_size,nsmul_eq_mul]
  norm_num; ring

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
