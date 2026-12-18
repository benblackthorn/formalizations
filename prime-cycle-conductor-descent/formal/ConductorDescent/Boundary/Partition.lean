module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.Statements.ShortSums

/-!
# An indexed partition of a sum of prime cycles
-/

public section

namespace ConductorDescent.Boundary

/-- Keep the phases and number the occurrences of cycles, including repetitions. -/
theorem Cycles.partition {k : ℕ} {X : Multiset ℂ} (cyc : Cycles k X) : PrimePartition k X := by
  induction cyc with
  | nil => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | cons q a qp qk ha _ ih =>
    obtain ⟨n, r, c, w, valid, eq⟩ := ih
    refine ⟨n + 1, Fin.cons q r, Fin.cons a c, Fin.cons (root q) w, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨qp, qk, ha, root_primitive q qp.ne_zero⟩
      simp only [Fin.cons_succ]
      exact valid j
    rw [Fin.sum_univ_succ, eq]
    simp only [Fin.cons_succ, Fin.cons_zero]
    rfl

end ConductorDescent.Boundary
