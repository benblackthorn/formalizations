module

public import ConductorDescent.Further.Matrix.Evaluate
import ConductorDescent.Further.Matrix.Odd
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Independent bounds for the two blocks

If each row is supported on one side, the least common multiple of
the two determinants suffices. A prime power dividing it must divide
one of them in full.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n d : ℕ} {M : Comparisons (l+1) n}


theorem side_bound (M : Comparisons (l+1) n) (b : Bool) :
    ∃ t, 0 < t ∧ t ≤ 2 ^ l ∧ Clears (part M b) t := by
  obtain ⟨A, h⟩ := complete (part M b)
  refine ⟨A.det.natAbs, Int.natAbs_pos.mpr h.nz, ?_, h.clears⟩
  have costs (i : Fin l) : RowCost (i ∈ (Finset.univ : Finset (Fin l))) (A i) := by
    rcases h.rows i with ⟨j, e⟩ | ⟨e, _⟩
    · simpa [e] using part_cost M b j
    rw [e]
    exact .inl (edge_single i)
  simpa using abs_limit (mono_bound _ A costs)

theorem separated (no : ¬HasCross M)
    (hf : Clears (part M false) d) (ht : Clears (part M true) d) :
    Clears (row M) d := by
  intro x a good
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have split : Sum.elim u v = x := by funext i; cases i <;> rfl
  have both (j : Fin n) : a ∣ part M false j ⬝ᵥ u + part M true j ⬝ᵥ v := by
    rw [← both_parts, split]
    exact good j
  have each (j : Fin n) : a ∣ part M false j ⬝ᵥ u ∧ a ∣ part M true j ⬝ᵥ v := by
    rcases no_cross no j with eq | eq <;> simpa [eq] using both j
  obtain ⟨y, hy⟩ := hf u a (fun j => (each j).1)
  obtain ⟨z, hz⟩ := ht v a (fun j => (each j).2)
  refine ⟨Sum.elim y z, fun j => ?_⟩
  rw [← split, both_parts, both_parts, mul_add, mul_add, hy, hz]

theorem power_lcm {p i a b : ℕ} (prime : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (dvd : p ^ i ∣ a.lcm b) : p ^ i ∣ a ∨ p ^ i ∣ b := by
  rw [prime.pow_dvd_iff_le_factorization (Nat.lcm_pos ha hb).ne',
    Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply, le_sup_iff] at dvd
  rwa [prime.pow_dvd_iff_le_factorization ha.ne',
    prime.pow_dvd_iff_le_factorization hb.ne']

theorem separate_bound (no : ¬ HasCross M) :
    ∃ d, 0 < d ∧ KillsComparisonTorsion M d ∧
      ∀ q r : ℕ, q.Prime → q ^ r ∣ d → q ^ r ≤ 2 ^ l := by
  obtain ⟨a, ha, sa, ca⟩ := side_bound M false
  obtain ⟨b, hb, sb, cb⟩ := side_bound M true
  refine ⟨_, Nat.lcm_pos ha hb, annihilates (separated no
    (ca.multiple (Nat.dvd_lcm_left _ _)) (cb.multiple (Nat.dvd_lcm_right _ _))), ?_⟩
  intro q r prime dvd
  rcases power_lcm prime ha hb dvd with h | h
  · exact (Nat.le_of_dvd ha h).trans sa
  exact (Nat.le_of_dvd hb h).trans sb

end ConductorDescent.Further.Minors
