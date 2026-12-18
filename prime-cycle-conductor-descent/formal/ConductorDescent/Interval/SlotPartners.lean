module

public import ConductorDescent.Interval.Incidence
public import ConductorDescent.Interval.SlotCoordinates
import ConductorDescent.Interval.Normalization

/-!
# Completing the target of each incidence

After the missing marked occurrence is restored, a source has exactly
one partner in each eligible target slot, irrespective of the ratio
specified for the two slots.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v w

open Finset
open scoped Classical

namespace Slots

variable {p : ℕ} {G : Type u} {J : Type v} {E : Type w} [AddCommGroup E]
  (A : Slots p J G) (a : J → E) (d : E) (r : Ratios p J)

/-- The source and target slots have difference d. Their letter ratio
is the one specified for these two slots. -/
@[expose]
def hit (x y : G) : Prop :=
  gap a (A.slot x) (A.slot y) = d ∧
    A.letter x = (r (A.slot x) (A.slot y)).val * A.letter y

/-- The added occurrence is the missing partner for this site. -/
@[expose]
def missing (x : G) : Prop :=
  (A.slot x).elim 0 a = d ∧ A.letter x = (r (A.slot x) none).val

theorem hit_reverse (hp : p ≠ 0) : flip (A.hit a d r) = A.hit a (-d) (backRatio r) := by
  funext x y
  apply propext
  simp only [flip, hit, gap, backRatio, invPhase]
  rw [← neg_eq_iff_eq_neg, neg_sub,
    eq_inv_mul_iff_mul_eq₀ (letter_ne_zero hp (r (A.slot y) (A.slot x)).2)]
  exact and_congr Iff.rfl eq_comm

variable [Fintype G] [Fintype J]

theorem partners (hp : 0 < p) (x : G) :
    (univ.filter (A.hit a d r x)).card + (if A.missing a d r x then 1 else 0) =
      (univ.filter fun j => gap a (A.slot x) j = d).card := by
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp)).fintype
  let f (y : Option G) := if gap a (A.slot x) (A.coord y).1 = d ∧
      A.letter x = (r (A.slot x) (A.coord y).1).val * (A.coord y).2.val
    then (1 : ℕ) else 0
  have count : ∑ y, f y = (univ.filter fun j => gap a (A.slot x) j = d).card := by
    rw [← A.coord.symm.sum_comp f, Fintype.sum_prod_type, card_filter]
    apply sum_congr rfl
    intro j _
    simp only [f, A.coord.apply_symm_apply]
    exact colour_one hp.ne' (A.coord (some x)).2 (r (A.slot x) j) _
  rw [Fintype.sum_option] at count
  have add : f none = if A.missing a d r x then 1 else 0 := by
    simp [f, missing, A.mark, A.white, gap]
    congr 1
  rw [add, Nat.add_comm] at count
  rw [card_filter]
  refine Eq.trans (congrArg (· + _) ?_) count
  apply sum_congr rfl
  intro i _
  simp only [f, hit, slot, letter]
  congr 1

end Slots

end ConductorDescent.Interval
