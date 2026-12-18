module

public import ConductorDescent.Applications.TimeCharacter
public import Mathlib.Algebra.CharP.Defs
import ConductorDescent.Applications.BinarySpectrum
import ConductorDescent.Applications.LineTransform
import ConductorDescent.Applications.OverlapContradiction

/-!
# Nonvanishing of binary indicators

A zero at one primitive time character would make every intersection
with a nonsquare dilation divisible by five. The two bounds for the
second factorial moment rule this out.
-/

public section

namespace ConductorDescent

open BinaryOverlap

/-- Every nonempty proper subset of size divisible by five has nonzero
spectrum at every primitive twenty-ninth root in characteristic five. -/
theorem binary_indicator_nonzero {K : Type*} [Field K] [CharP K 5]
    {ω : K} (hω : IsPrimitiveRoot ω 29) {S : Finset (ZMod 29)}
    (hm : 5 ∣ S.card) (hp : 0 < S.card) (hl : S.card < 29) :
    ∑ x ∈ S, ω ^ x.val ≠ 0 := by
  intro hz
  obtain ⟨q, hq, hn⟩ := nondivisible_line hm hp hl
  have hr := (Finset.mem_product.mp hq).1
  have he := transform_inversion hω q (zero_product hω hm hz hr)
  have hu : (↑(29 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 5 _).mp (by decide)
  exact hn ((CharP.cast_eq_zero_iff K 5 _).mp ((mul_eq_zero.mp he).resolve_right hu))

end ConductorDescent
