module

public import ConductorDescent.Interval.ThirdTables
import ConductorDescent.Interval.SingleCuts

/-!
# Three shapes with a binary cut

For rows supported on grades zero, one and minus one the
mask of both nonzero grades counts all exits from zero.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {p : Shape} {ε : Bool}

/-- Support in the three indicated grades in both rows. -/
@[expose]
def Binary (p : Shape) : Prop :=
  Only 1 (counts p.1 1) ∧ Only 1 (counts p.2 1)

/-- The corresponding binary mask on differences. -/
def mask (i : Fin 7) : Bool := decide (i = 1 ∨ i = -1)

private theorem changes {m : Fin 7 → ℕ} (s : Only 1 m) : Accepts m mask := by
  intro i j hi hj
  exact (by decide : ∀ i j, (i = 0 ∨ i = 1 ∨ i = -1) → (j = 0 ∨ j = 1 ∨ j = -1) →
    mask (i-j) = (mask i != mask j)) i j (s i hi) (s j hj)

omit [Group G] in
private theorem selected_eq {m : Fin 7 → ℕ} (s : Only 1 m) (h : Uniform (adjoin a) m) :
    selected a mask = (sites (grade ∘ a) 0)ᶜ := by
  ext x
  simp only [selected, mask, sites, mem_filter, mem_univ, true_and, mem_compl,
    Function.comp_apply, decide_eq_true_eq]
  exact (by decide : ∀ i : Fin 7, (i = 0 ∨ i = 1 ∨ i = -1) →
    (i = 1 ∨ i = -1 ↔ i ≠ 0)) _ (s _ (h.used x))

theorem Binary.cuts (s : Binary p) (h : Oriented a b p ε) (t : G) :
    7 ∣ cross (sites (grade ∘ a) 0)ᶜ t + cross (sites (grade ∘ b) 0)ᶜ t := by
  have step (S : Finset G) : cross S (turn ε t) = cross S t := by
    cases ε
    · rfl
    have eq := cross_add_overlap S t⁻¹
    rw [cuts_inv S S] at eq
    exact Nat.add_right_cancel (eq.trans (cross_add_overlap S t).symm)
  rw [← selected_eq s.1 h.left, ← selected_eq s.2 h.right, ← step (selected b mask)]
  apply (show Nat.Coprime 7 2 by decide).dvd_of_dvd_mul_left
  rw [mul_add, ← h.left.selected_cross (changes s.1), ← h.right.selected_cross (changes s.2),
    ← sum_add_distrib]
  refine dvd_sum fun d _ => ?_
  split
  next e =>
    exact h.divides (fun eq => by rw [eq] at e; exact Bool.false_ne_true e) t
  simp

end ConductorDescent.Interval.Third
