module

public import Cyc22SevenCoefficients
public import Cyc22SevenPascal

/-!
# Exhaustion of the minority signs and deletion on every majority-seven child
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem plus_live : plus ⊆ live := by rw [← list_live]; decide

private theorem minus_live : minus ⊆ live := by rw [← list_live]; decide

private theorem sym_live : symmetricColour ⊆ live := by rw [← list_live]; decide

private theorem plus_read : digits plus = posDigits := rfl

private theorem minus_read : digits minus = negDigits := rfl

private theorem sym_read : digits symmetricColour = symDigits := rfl

/-- The two scalar restrictions allow exactly three sets in the fixed coordinates.
This classifies solutions of the moment equations, not complex dependences. -/
theorem exact_colours (E : Finset F) :
    (E ⊆ live ∧ (E.card = 3 ∨ E.card = 4) ∧
      (∑ r ∈ E, (r^2-1)) = 0 ∧ (∑ r ∈ E, (r^3-r)) = 0) ↔
      E = plus ∨ E = minus ∨ E = symmetricColour := by
  constructor
  · rintro ⟨hE, h⟩
    have hd := (digits_iff (digits E) (digits_small E)).mp ((pass_iff hE).mpr h)
    rcases hd with hp | hm | hs
    · exact .inl (digits_injective hE plus_live (hp.trans plus_read.symm))
    · exact .inr (.inl (digits_injective hE minus_live (hm.trans minus_read.symm)))
    · exact .inr (.inr (digits_injective hE sym_live (hs.trans sym_read.symm)))
  rintro (rfl | rfl | rfl)
  · refine ⟨plus_live, (pass_iff plus_live).mp ?_⟩
    exact (digits_iff _ (digits_small plus)).mpr (.inl plus_read)
  · refine ⟨minus_live, (pass_iff minus_live).mp ?_⟩
    exact (digits_iff _ (digits_small minus)).mpr (.inr (.inl minus_read))
  · refine ⟨sym_live, (pass_iff sym_live).mp ?_⟩
    exact (digits_iff _ (digits_small symmetricColour)).mpr (.inr (.inr sym_read))

/-- All positive original (8,9) masks of row majority seven already lie in the
single-column deletion family. No chart, count, row relation or colour is assumed. -/
theorem seven_one_deleted {q : C22ProjectiveRoot} {U V : Shore}
    (hc : (U,V) ∈ positiveSites q 8 9) (hu : majority U = 7) :
    (U,V) ∈ EightField.deleted := by
  by_contra hn
  obtain ⟨E, hE, hs, h₂, h₃, hp, hm, hz⟩ := residual_requires_other hc hu hn
  rcases (exact_colours E).mp ⟨hE, hs, h₂, h₃⟩ with h | h | h
  · exact hp h
  · exact hm h
  · exact hz h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
