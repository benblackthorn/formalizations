module

public import ConductorDescent.Further.Family.Integer
import ConductorDescent.Further.Matrix.Bound
import Mathlib.Data.Fintype.EquivFin

/-!
# All congruent incidences

Use one comparison for every pair of incidences with the same residue. This
includes the pairs arising in each corrected list, regardless of how that
list was split into cycles.
-/

public section

namespace ConductorDescent.Further.Family

variable {h L : ℕ}

/-- The information required of the divisor left in the conductor. -/
@[expose] def Small (h g : ℕ) : Prop :=
  (∀ q j : ℕ, q.Prime → Odd q → 1 ≤ j → q ^ j ∣ g → q ^ j ≤ comparisonBound h) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ∣ g → q ≤ if h = 4 then 19 else comparisonBound h

/-- The integer heights preserve every comparison and respect both marks. -/
theorem lift_residues [NeZero h] (pos : 0 < L)
    (x : Bool → Fin h → ℤ) (mark : ∀ b, x b 0 = 0) :
    ∃ g : ℕ, g ∣ L ∧ Small h g ∧ ∃ w : Bool → Fin h → ℤ, (∀ b, w b 0 = 0) ∧
      (∀ b j, ((L / g : ℕ) : ℤ) ∣ x b j - w b j) ∧
      ∀ e f, (L : ℤ) ∣ incidenceValue x e - incidenceValue x f →
        incidenceValue w e = incidenceValue w f := by
  classical
  let I := {i : Incidence h × Incidence h //
    (L : ℤ) ∣ incidenceValue x i.1 - incidenceValue x i.2}
  let idx := (Fintype.equivFin I).symm
  let M : Comparisons h (Fintype.card I) := fun j => (idx j).val
  obtain ⟨d, smith, bound, _⟩ := comparison_torsion _ _ M
  obtain ⟨w, hw, congr, match₀⟩ := lift_in_matrix M smith pos x mark (fun j => (idx j).2)
  have gd := Nat.gcd_dvd_left d L
  refine ⟨d.gcd L, Nat.gcd_dvd_right d L, ⟨?_, ?_⟩, w, hw, congr, ?_⟩
  · exact fun q j p o a dv => bound q j p o a (dv.trans gd)
  · intro q p o dv
    split
    · subst h
      exact four_slot_primes.1 _ M d q smith p o (dv.trans gd)
    · simpa using bound q 1 p o le_rfl (by simpa using dv.trans gd)
  · intro e f hx
    obtain ⟨j, hj⟩ := idx.surjective ⟨(e, f), hx⟩
    simpa only [M, hj] using match₀ j

end ConductorDescent.Further.Family
