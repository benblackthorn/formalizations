module

public import Cyc22CenteredDeterminant

/-!
# The three even double swaps on the centered quartet
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem flip₁ (f g h j : F → ℂ) (a b c d : F) :
    alt f g h j a b c d = alt f g h j d c b a := by
  unfold alt triple
  ring

private theorem flip₂ (f g h j : F → ℂ) (a b c d : F) :
    alt f g h j a b c d = alt f g h j c d a b := by
  unfold alt triple
  ring

private theorem flip₃ (f g h j : F → ℂ) (a b c d : F) :
    alt f g h j a b c d = alt f g h j b a d c := by
  unfold alt triple
  ring

private theorem missing (a b c : F) (h : a+b+c = 0) :
    -a-b = c ∧ -a-c = b ∧ -b-c = a := by
  have hc : c = -(a+b) := by
    calc
      c = a+b+c-(a+b) := by ring
      _ = _ := by rw [h, zero_sub]
  rw [hc]
  exact ⟨by ring, by ring, by ring⟩

/-- The opposite row scale gives exactly the same signed value on each
extra frequency. This is a complex identity, not equality of norms. -/
theorem reflected (q : C22ProjectiveRoot) (u : F) (p : Frame) (d : F)
    (hd : d = -2*p.a ∨ d = -2*p.b ∨ d = -2*p.c) :
    chord q u p d = chord q (-u) p d := by
  obtain ⟨hab,hac,hbc⟩ := missing p.a p.b p.c p.col
  rcases hd with rfl | rfl | rfl
  · rw [← mirror q u p _ (-p.a), hab, hac,
      show -p.a-p.a = -2*p.a by ring, show -p.a-(-2*p.a) = p.a by ring]
    exact flip₁ _ _ _ _ _ _ _ _
  · have hba : -p.b-p.a = p.c := by rw [← hab]; ring
    rw [← mirror q u p _ (-p.b), hba, hbc,
      show -p.b-p.b = -2*p.b by ring, show -p.b-(-2*p.b) = p.b by ring]
    exact flip₂ _ _ _ _ _ _ _ _
  · have hca : -p.c-p.a = p.b := by rw [← hac]; ring
    have hcb : -p.c-p.b = p.a := by rw [← hbc]; ring
    rw [← mirror q u p _ (-p.c), hca, hcb,
      show -p.c-p.c = -2*p.c by ring, show -p.c-(-2*p.c) = p.c by ring]
    exact flip₃ _ _ _ _ _ _ _ _

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered
end
