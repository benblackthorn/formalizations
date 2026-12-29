module

public import Cyc22SevenRestore

/-!
# Support recovery uses the same row labels as column restoration
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Row x is present with nonzero coefficient exactly outside the missing fifth-power
class. In particular the singleton residue is present in the majority. -/
theorem support_class (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (y h a : F) (ha : a ≠ 0) (A : F → ℂ) (B η : ℂ) (hb : B ≠ 0) (hη : η ≠ 0)
    (hv : ∀ r : F, r ≠ 0 → r ≠ a → residual q M y h A B η r = 0) :
    ∃ σ : F, (σ = 1 ∨ σ = -1) ∧ y ∈ M ∧
      ∀ x : F, (x ∈ M ∧ A x ≠ 0) ↔ (y-x)^5 ≠ σ := by
  have hz := restore q M hM y h a ha A B η hv
  obtain ⟨i, hi, _, _, _, _, hn⟩ := repeated_class M hM y
  have hy : y-i ≠ 0 := by intro h; exact hn (by rw [h]; simp)
  have base := two_hole_identity q M y h a ha A B η hv i
  rw [atRow, ite_eq_right hi, zero_add, hz, zero_mul, add_zero] at base
  have eq (x : F) : atRow q M y h A η x = 0 ↔ (y-x)^5 = (y-i)^5 := by
    have e := two_hole_identity q M y h a ha A B η hv x
    rw [hz, zero_mul, add_zero, ← base] at e
    rw [← price_class_iff q]
    constructor
    · intro h0
      rw [h0, zero_add] at e
      exact mul_left_cancel₀ hb e
    · intro hc
      rw [hc] at e
      exact add_right_cancel (e.trans (zero_add _).symm)
  have key (x : F) : (x ∈ M ∧ A x ≠ 0) ↔ (y-x)^5 ≠ (y-i)^5 := by
    change (x ∈ M ∧ A x ≠ 0) ↔ ¬ (y-x)^5 = (y-i)^5
    rw [← not_congr (eq x)]
    by_cases hx : x ∈ M <;>
      simp [atRow, hx, hη, capWave_ne q, show (11 : ℂ) ≠ 0 by norm_num]
  have hyM : y ∈ M := ((key y).mpr (by simpa using hn.symm)).1
  exact ⟨(y-i)^5, fifth_sign _ hy, hyM, key⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
