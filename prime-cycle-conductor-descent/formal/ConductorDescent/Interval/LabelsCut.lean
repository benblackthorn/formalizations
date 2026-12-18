module

public import ConductorDescent.Interval.LabelsMass
import ConductorDescent.Interval.ParityCuts
import ConductorDescent.Interval.Normalization

/-!
# Crossings selected by a two-colouring

A function on the directed differences need agree with differences
of colours only on the actual slots. The number of affected sites
is the number of selected full slots times their prime length.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} {J : Type v} {W V : G → ℂ}
  {E : Type} [AddCommGroup E]

/-- Compatibility of a two-colouring with every difference of one row. -/
@[expose]
def Accepts (a : J → E) (f : E → ZMod 2) : Prop :=
  ∀ i j, f (gap a i j) = gap (f ∘ a) i j

variable (A : Marked k p J W) (B : Marked k p J V) (f : Label k → ZMod 2)

/-- The actual sites of colour one. -/
@[expose]
noncomputable def chosen [Fintype G] : Finset G :=
  univ.filter fun x => (A.slots.slot x).elim 0 (f ∘ A.code) ≠ 0

theorem chosen_card [Fintype G] [Fintype J] (hp : 0 < p) :
    (chosen A f).card = (univ.filter fun i => f (A.code i) ≠ 0).card * p := by
  let F (x : Option G) :=
    if (A.slots.coord x).1.elim 0 (f ∘ A.code) ≠ 0 then 1 else (0 : ℕ)
  have total : (chosen A f).card = ∑ x, F x := by
    rw [chosen, card_filter, Fintype.sum_option]
    simp only [F, A.slots.mark, Option.elim_none, ne_eq, not_true_eq_false,
      ↓reduceIte, zero_add, Slots.slot]
    rfl
  let : Fintype (Phase p) := (Set.finite_of_encard_eq_coe (encard_roots hp)).fintype
  rw [total, ← A.slots.coord.symm.sum_comp F, Fintype.sum_prod_type,
    Fintype.sum_option, card_filter]
  simp [F, phase_card hp, mul_comm p, sum_mul, -sum_boole]

private theorem edge (x y : ZMod 2) :
    (if x - y ≠ 0 then 1 else 0) =
      (if x ≠ 0 ∧ ¬ y ≠ 0 then 1 else 0) + (if ¬ x ≠ 0 ∧ y ≠ 0 then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> decide

variable [Fintype G] [Group G]

private theorem both (h : Accepts A.code f) (t : G) :
    (∑ x, if f (gap A.code (A.slots.slot x) (A.slots.slot (x * t))) ≠ 0 then 1 else 0) =
      2 * cross (chosen A f) t := by
  rw [two_mul]
  conv_rhs => rhs; rw [← cross_compl]
  rw [cross_indicator, cross_indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [h, gap, edge]
  simp [chosen]

theorem cross_dvd (pp : p.Prime) (lo : 3 ≤ p) (l : IsRow k W) (r : IsRow k V)
    (cycles : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    (x : Accepts A.code f) (y : Accepts B.code f) (t : G) :
    p ∣ cross (chosen A f) t + cross (chosen B f) t := by
  by_cases ht : t = 1
  · simp [ht, cross_one]
  have z : f 0 = 0 := by simpa [gap] using x none none
  have h := selected pp.pos (cycles t ht) _ (direction_value A B l r t) (fun d => f d ≠ 0)
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at h
  simp [direction, z, -sum_boole] at h
  suffices d : p ∣ 2 * (cross (chosen A f) t + cross (chosen B f) t) by
    exact (pp.dvd_mul.mp d).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) lo)
  rw [mul_add, ← both A f x, ← both B f y]
  convert! h using 1
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> congr 1

end ConductorDescent.Interval.Labels
