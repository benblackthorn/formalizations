module

public import ConductorDescent.SmallNorm.TernaryRoles

/-!
# Joining blocks of checked readings
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {a n m i : ℕ}

theorem block_mem (ok : block a n = true) (lo : a ≤ i) (hi : i < a + n) :
    (catalogue i).passes := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp ok (i - a) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  exact h

theorem block_join (left : block a n = true) (right : block (a + n) m = true) :
    block a (n + m) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  apply decide_eq_true
  have lt := List.mem_range.mp mem
  by_cases test : i < n
  · exact block_mem left (by omega) (by omega)
  exact block_mem right (by omega) (by omega)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
