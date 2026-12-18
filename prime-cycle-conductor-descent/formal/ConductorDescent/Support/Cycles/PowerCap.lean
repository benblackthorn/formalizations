module

public import ConductorDescent.Support.Cycles.Counts

/-!
# Power multiplicity along a list of cycles

A cycle contributes at most one occurrence unless its length equals
the prime exponent. In that case it contributes at most its length.
-/

public section

namespace ConductorDescent.Interval.Time

open Boundary

variable {k p : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem Packing.power_cap (h : Packing k X L) (hk : k ≠ 0) (pp : p.Prime) (z : ℂ) :
    powerCount p z X ≤ L.length + (p - 1) * L.count p := by
  induction h with
  | nil => simp [powerCount]
  | @cons q a _ _ qp _ ha _ ih =>
    rw [powerCount_add,List.length_cons,List.count_cons]
    by_cases eq : q = p
    · subst q
      have top := powerCount_le p z (cycleBag p a)
      rw [card_cycleBag] at top
      simp only [beq_self_eq_true,ite_true,Nat.mul_add,Nat.mul_one]
      omega
    have top := powerCount_other hk pp qp eq z ha
    simp only [beq_iff_eq,eq,ite_false,Nat.add_zero]
    omega

end ConductorDescent.Interval.Time
