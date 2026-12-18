module

public import ConductorDescent.Further.AtFortyFour.Equality
import ConductorDescent.Further.FortyFour
import ConductorDescent.Applications.DigitCounts
import ConductorDescent.Applications.PowerStability
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A cyclic ternary example of length forty-four

The first record of Moreno-Mejía and Jiménez-Hernández, file
`pares/ternary_LP_44.txt` in doi:10.5281/zenodo.24526883.
The entries at (i,j) have cyclic index 33i+12j modulo 44.
We check both row sums and every nonidentity lag by counting digits.
-/

public section

namespace ConductorDescent.Examples

private abbrev Sites := CyclicTime 4 × CyclicTime 11

private def index (x : Sites) : Fin 44 :=
  ⟨(33*x.1.toAdd.val+12*x.2.toAdd.val)%44, Nat.mod_lt _ (by decide)⟩

private def first (x : Sites) : Fin 3 :=
  #[0, 0, 0, 0, 1, 0, 1, 2, 1, 0, 2, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 2,
    0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1, 2, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1][(index x).val]'(index x).isLt

private def second (x : Sites) : Fin 3 :=
  #[2, 0, 2, 1, 0, 1, 2, 0, 1, 1, 2, 0, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1,
    1, 0, 1, 2, 0, 2, 1, 0, 2, 2, 1, 0, 1, 0, 2, 1, 1, 2, 0, 0, 2, 2][(index x).val]'(index x).isLt

/-- In the alphabet of ninth roots both conductors are three. -/
theorem pair_at_forty_four :
    TimeFortyFour (CyclicTime 4 × CyclicTime 11) ∧
    ∃ A B,
      (A,B) ∈ normalizedPairs (3^2) (CyclicTime 4 × CyclicTime 11) ∧
        A ≠ B ∧ rowConductor A = 3 ∧ rowConductor B = 3 := by
  have h : TimeFortyFour Sites := Or.inl ⟨MulEquiv.refl _⟩
  have r := Complex.isPrimitiveRoot_exp 3 (by decide)
  have pair := pair_of_digit_counts r (by decide) first second 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have full := normalized_subset_of_dvd (by decide : 3 ∣ 3 ^ 2) pair
  have eq := equal_conductors_at_forty_four 3 2 Sites Nat.prime_three
    (by decide) (by decide) h _ _ full
  obtain ⟨_,_,_,b,lo,hi,u,_⟩ := row_at_forty_four 3 1 Sites Nat.prime_three
    (by decide) (by decide) (by decide) _ pair.1.1 pair.2.1
  rw [show b = 1 by omega, pow_one] at u
  refine ⟨h,_,_,full,?_,u,eq.symm.trans u⟩
  intro bad
  have e := r.pow_inj (first 1).isLt (second 1).isLt (congrFun bad 1)
  exact (by decide : (first 1).val ≠ (second 1).val) e

end ConductorDescent.Examples
