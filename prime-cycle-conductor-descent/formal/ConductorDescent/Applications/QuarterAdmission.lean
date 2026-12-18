module

public import ConductorDescent.Applications.QuarterCost

/-!
# Locating a genuine quarter refinement

A represented choice above a parent reaches an admitted
record. At that record its comparison score is read without
the invalid-record convention.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

variable {g : Group} {ds : Book} {x i a b : ℕ}

theorem Paid.admission (h : Paid g ds) (hi : i < ds.length) (hx : host g i = x)
    (ha : a < 462) (hb : b < 462) (hu : Positive.admissible x a b = true) :
    (trial g ds).admits (code i a b) ∧ score g ds (code i a b) = orient g i a b := by
  have hh : holds ds i a b = true := by
    apply (holds_iff _ _ _ _).mpr
    subst x
    exact ⟨ha,hb,Positive.listed (h.done _ (Nat.zero_le _) hi) ha hu⟩
  obtain ⟨hp,he,ho⟩ := read_code i ha hb
  have hv : score g ds (code i a b) = orient g i a b := by
    rw [score_eq, hp, he, ho, ite_eq_left hh]
  exact ⟨⟨code_lt (hi.trans_le h.bound) ha hb,hv.trans_lt (orient_lt _ _ _ _)⟩,hv⟩

end ConductorDescent.Pentagon.Quarter
