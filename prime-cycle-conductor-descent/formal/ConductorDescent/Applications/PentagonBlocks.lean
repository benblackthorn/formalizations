module

public import ConductorDescent.Applications.PentagonPrices

/-!
# Products of admissible column choices

Gather each possible first or second child into a vector of
time columns. The number of such vectors is the product of the
separate coefficient counts.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


variable {s : Stage} {x r : ℕ}

/-- Equal mass in every parent column. -/
@[expose]
def Regular (s : Stage) (r : ℕ) : Prop :=
  ∀ j < s.k, total (s.count r j) s.alphabet = 2*(12/s.k)

/-- All candidate vectors at this parent. -/
@[expose]
def whole (s : Stage) (r : ℕ) :=
  Fintype.piFinset (fun j : Fin s.k =>
    choices s.alphabet (s.count r j) (weight s) (target s r j))

/-- One selected child as a vector of time columns. -/
@[expose]
def block (s : Stage) (b : Bool) (x : ℕ) (j : Fin s.k) (d : Fin s.alphabet) :=
  child s x b j d

theorem card_whole (hr : Regular s r) :
    (whole s r).card = multiply (fee s r) s.k := by
  rw [whole, Fintype.card_piFinset, multiply_eq, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => card_choices _ _ ?_
  rw [hr j j.isLt, radix]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem block_mem (hx : s.Admits x) (hr : Regular s (s.source x)) (b : Bool) :
    block s b x ∈ whole s (s.source x) := by
  rw [whole, Fintype.mem_piFinset]
  intro j
  refine Finset.mem_filter.mpr ⟨?_, value hx j.isLt b (hr j j.isLt)⟩
  rw [box, Fintype.mem_piFinset]
  intro d
  apply Finset.mem_range.mpr
  rw [← child_add hx j.isLt b d.isLt]
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

end ConductorDescent.Pentagon.Count
