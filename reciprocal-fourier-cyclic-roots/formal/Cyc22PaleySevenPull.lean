module

public import Cyc22PaleySevenPattern
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open Polynomial

/-- Affine polynomial substitution followed by division by the scale factor. -/
@[expose] def pull (A : Polynomial F) (p d z : F) : Polynomial F :=
  C (z⁻¹) * A.comp (C p + X * C d)

theorem pull_read (A : Polynomial F) (p d z x : F) :
    (pull A p d z).eval x = z⁻¹ * A.eval (p+x*d) := by
  simp only [pull,eval_mul,eval_C,eval_comp,eval_add,eval_X]

theorem pull_bound {A : Polynomial F} (ha : A.natDegree < 6) (p d z : F) :
    (pull A p d z).natDegree < 6 := by
  have hd : (C p+X*C d).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_C]; decide
    · apply (natDegree_mul_le).trans
      rw [natDegree_C,natDegree_X]
  unfold pull
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt natDegree_comp_le
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left A.natDegree hd).trans (by rw [mul_one])) ha

theorem undo_pull (A : Polynomial F) (p d z x : F) (hz : z ≠ 0) :
    A.eval (p+x*d) = z*(pull A p d z).eval x := by
  rw [pull_read,← mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem signed_ratio {s z x : F} (hs : s ≠ 0)
    (hz : z=s ∨ z= -s) (hx : x=s ∨ x= -s) : IsSign (z⁻¹*x) := by
  rcases hz with rfl|rfl <;> rcases hx with rfl|rfl <;>
    simp [IsSign,hs]

theorem affine_value (p : F) {d : F} (hd : d ≠ 0) (x : F) : ∃ u, p+u*d=x :=
  ⟨(x-p)/d,by rw [div_mul_cancel₀ _ hd]; ring⟩

theorem pull_test {A : Polynomial F} {p d s t : F}
    (ha : A.natDegree < 6) (ht : t=2 ∨ t=3) (hs : s ≠ 0)
    (hh : ∀ i ∉ SixField.tri t, A.eval (p+i*d) = s ∨ A.eval (p+i*d) = -s) :
    ∃ z : F, z ≠ 0 ∧ (pull A p d z = C 1 ∨
      ∃ h ∈ SixField.tri t, pull A p d z = rotor h) := by
  let z := A.eval (p+4*d)
  have hg : z=s ∨ z= -s := hh 4 (by rcases ht with rfl|rfl <;> decide)
  have hz : z ≠ 0 := by rcases hg with e|e <;> rw [e] <;> simp [hs]
  refine ⟨z,hz,projected_shape (pull_bound ha _ _ _) ?_ ht ?_⟩
  · rw [pull_read]
    exact inv_mul_cancel₀ hz
  · intro i hi
    rw [pull_read]
    exact signed_ratio hs hg (hh i hi)

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
