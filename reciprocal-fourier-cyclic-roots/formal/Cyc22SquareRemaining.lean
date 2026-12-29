module

public import Cyc22SquareLossBudget
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- The boundary is retained. For instance, (4,4) survives. -/
abbrev RemainingShape (m n : ℕ) : Prop :=
  (m=4 ∧ n=4) ∨ (m=5 ∧ n=5) ∨ (m=5 ∧ n=6) ∨
  (m=6 ∧ n=7) ∨ (m=6 ∧ n=8) ∨ (m=7 ∧ n=8) ∨
  (m=7 ∧ n=9) ∨ (m=7 ∧ n=10) ∨ (m=8 ∧ n=9) ∨
  (m=8 ∧ n=10) ∨ (m=9 ∧ n=10)

private theorem remaining_small : ∀ m n : Fin 11,
    (RemainingShape m.val n.val ↔ SimpleShape m.val n.val ∧ n.val+4 ≤ 2*m.val) ∧
    (n.val+4 > 2*m.val → chartCount m.val n.val = 0) := by
  decide

theorem remaining_iff {m n : ℕ} (h : SimpleShape m n) :
    RemainingShape m n ↔ n+4 ≤ 2*m := by
  have hr := remaining_small ⟨m,lt_of_le_of_lt h.1 h.2.1⟩ ⟨n,h.2.1⟩
  exact hr.1.trans (and_iff_right h)

/-- Works on every rectangular or square size in the size order.
Does not count any site at equality. -/
theorem no_positive_below (q : C22ProjectiveRoot) {m n : ℕ}
    (hm : m ≤ n) (hs : 2*m < n+4) : positiveSites q m n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ hp
  obtain ⟨hx,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hx
  change U.card = m at hu
  change V.card = n at hv
  have h := loss_budget (q := q) (U := U) (V := V) (by omega) hf hl
  omega

/-- Fifty simple sizes, including the empty ones, have no fitting
positive masks. No tie or unbalanced parity choice is omitted. -/
theorem simple_empty_count (q : C22ProjectiveRoot) {m n : ℕ}
    (h : SimpleShape m n) (he : ¬ RemainingShape m n) :
    (positiveSites q m n).card = chartCount m n := by
  have hs := lt_of_not_ge (mt (remaining_iff h).mpr he)
  have hr := remaining_small ⟨m,lt_of_le_of_lt h.1 h.2.1⟩ ⟨n,h.2.1⟩
  rw [no_positive_below q h.1 hs,Finset.card_empty]
  exact (hr.2 hs).symm

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
