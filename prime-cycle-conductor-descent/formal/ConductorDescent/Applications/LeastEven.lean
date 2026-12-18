module

public import ConductorDescent.Applications.LeastFull
import ConductorDescent.Applications.SignedMultiplicity
import ConductorDescent.Applications.DiagonalPacking
import ConductorDescent.Boundary.Roots

/-!
# At least ten additional sites at a fourth root

At a primitive fourth root of the parameter, a site of
height two modulo four has the nonidentity self-inverse
label. This class has at least ten sites by the signed
multiplicity theorem. Neither correction contributes.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open Refinement

/-- Number of sites with height two modulo four. -/
@[expose]
def twos (U : Heights) : ℕ := ∑ i, if U i % 4 = 2 then 1 else 0

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {z : ℂ}

private theorem angle (hz : IsPrimitiveRoot z 4) (a b : ℤ) :
    z ^ a = z ^ b ↔ 4 ∣ a - b := by
  have hn := hz.ne_zero (by decide)
  rw [← div_eq_one_iff_eq (zpow_ne_zero b hn), ← zpow_sub₀ hn, hz.zpow_eq_one_iff_dvd]
  rfl

private theorem signed (hz : IsPrimitiveRoot z 4) (a : ℤ) :
    orientedLabel (z ^ a) = orientedLabel (z ^ (2 : ℤ)) ↔ a % 4 = 2 := by
  constructor
  · intro he
    rcases oriented_equal he with h | h
    · rw [angle hz] at h
      omega
    rw [← zpow_neg, angle hz] at h
    omega
  intro he
  exact congrArg orientedLabel ((angle hz _ _).mpr (by omega))

private theorem letter (ha : IsRow 5 A) (hz : IsPrimitiveRoot z 4) (i : CyclicTime 29) :
    orientedLabel ((vary A U z i) ^ 5) = orientedLabel (z ^ (2 : ℤ)) ↔ U i % 4 = 2 := by
  have he : z ^ (5 : ℕ) = z := by rw [pow_succ, hz.pow_eq_one, one_mul]
  rw [vary, mul_pow, show (A i) ^ 5 = 1 from ha i, one_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm, zpow_mul, zpow_natCast, he, signed hz]

private theorem count (hf : Frame A B U V 5) (hz : IsPrimitiveRoot z 4) :
    occurrences (fun j => orientedLabel (augmented (vary A U z) (vary B V z) j ^ 5))
      (orientedLabel (z ^ (2 : ℤ))) = twos U + twos V := by
  have hn : orientedLabel 1 ≠ orientedLabel (z ^ (2 : ℤ)) := by
    rw [← zpow_zero z, ne_eq, signed hz]
    decide
  rw [occurrences_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  change ((if orientedLabel ((1 : ℂ) ^ 5) = _ then 1 else 0) +
      ∑ i, if orientedLabel ((vary A U z i) ^ 5) = _ then 1 else 0) +
    ((if orientedLabel ((1 : ℂ) ^ 5) = _ then 1 else 0) +
      ∑ i, if orientedLabel ((vary B V z i) ^ 5) = _ then 1 else 0) = _
  simp only [one_pow, ite_eq_right hn, zero_add, letter hf.first hz, letter hf.second hz, twos]

theorem ten_even (hf : Frame A B U V 5) (hh : Full U ∨ Full V) :
    10 ≤ twos U + twos V := by
  let z := Boundary.root 4
  have hz : IsPrimitiveRoot z 4 := Boundary.root_primitive _ (by decide)
  have hs := (hf.family (by decide)).circles z
    (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide))
  rw [← count hf hz]
  rcases hh with hu | hv
  · obtain ⟨i, hi⟩ := hu 2
    rw [← (letter hf.first hz i).mpr hi]
    exact hs.ten_sites (.inl (some i))
  obtain ⟨i, hi⟩ := hv 2
  rw [← (letter hf.second hz i).mpr hi]
  exact hs.ten_sites (.inr (some i))

end ConductorDescent.MinimalMotion
