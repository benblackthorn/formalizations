module

public import Cyc22SevenColourMinor
public import Cyc22SevenExtract

/-!
# The two-hole span for any actual minority, including a zero omitted frequency
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem full_colour (q : C22ProjectiveRoot) (E : Finset F) (u : F) :
    (∑ r : F, colourSign E r * capWave q (r*u)) = transform (capWave q) E u := by
  have hf : Finset.univ.filter (fun r : F => r ∈ E) = E := by ext; simp
  have hs : (∑ r : F, capWave q (r*u)) = (pulse u : ℂ) := by
    by_cases hu : u = 0
    · subst u
      simp [pulse, capWave_zero, show Fintype.card F = 11 from ZMod.card 11]
    · rw [capWave_sum q hu, pulse, ite_eq_right hu, Int.cast_zero]
  calc
    _ = ∑ r : F, (capWave q (r*u) - if r ∈ E then 2 * capWave q (r*u) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : r ∈ E
      · simp only [colourSign, ite_eq_left h]
        ring
      · simp only [colourSign, ite_eq_right h, one_mul, sub_zero]
    _ = _ := by
      rw [Finset.sum_sub_distrib, hs, ← Finset.sum_filter, hf, transform, Finset.mul_sum]

/-- Exact transform coefficients at the four sites missed by the original rows. -/
theorem colour_span {q : C22ProjectiveRoot} {U V : Shore} (R : Rows q U V) (C : Columns V) :
    ∃ a b : ℂ, ∀ t ∉ R.M,
      transform (capWave q) C.E (C.d*(c22ActualSiteResidue R.j-t)) =
        a * capWave q (C.d*(c22ActualSiteResidue R.j-t)) +
        b * capWave q (-(C.d*(c22ActualSiteResidue R.j-t))) := by
  let y := c22ActualSiteResidue R.j
  let A := fun x : F => -C.η / R.B * R.A x
  let f := majorityWave q R.M y C.z C.d A
  let g := fun r : F => colourSign C.E r - f r
  have hg (r : F) (hp : r ≠ 1) (hm : r ≠ -1) : g r = 0 :=
    sub_eq_zero.mpr (normalized_fit R C r hp hm).symm
  refine ⟨g 1, g (-1), ?_⟩
  intro t ht
  let u := C.d*(y-t)
  have hf : (∑ r : F, f r * capWave q (r*u)) = 0 := by
    have h := recover q R.M y C.z C.d C.hd A t
    rw [ite_eq_right ht] at h
    exact h
  change transform (capWave q) C.E u = g 1 * capWave q u + g (-1) * capWave q (-u)
  rw [← two_values q g hg, ← full_colour]
  simp only [g, sub_mul, Finset.sum_sub_distrib, hf, sub_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
