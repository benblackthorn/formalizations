module

public import ConductorDescent.Interval.PentadPrice

/-!
# Total charge over the subgroup

Allowing the identity as an additional lag gives all pairs of
sites in each fibre. Thus a transition from a label occurring
once to a label occurring four times can be charged at most
four times over the whole subgroup.
-/

public section

namespace ConductorDescent.Interval.Pentad

open Finset Digits
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {π : G →* Two}

private theorem fibre_sum (π : G →* Two) (A : G → Fin 5) (y : Two) (f : Fin 5 → ℕ) :
    (∑ x with π x = y, f (A x)) = ∑ i, f i * (line π A y).get i := by
  simpa only [Row.dot_sum,Row.get_ofFn] using line_sum π A y (Row.ofFn f)

theorem debt_le (π : G →* Two) (A : G → Fin 5) (y : Two) (w : Row) (p : Pair) :
    (∑ t ∈ Even.lifts π 1, debt π A w p y t) ≤ available w p (line π A y) := by
  have inner (x : G) (hx : π x = y) :
      (∑ t with π t = 1, shortage w p (A x) (A (x*t))) =
      ∑ z with π z = y, shortage w p (A x) (A z) := by
    exact sum_equiv (Equiv.mulLeft x) (fun t => by simp [hx]) (fun t _ => rfl)
  have sub : Even.lifts π 1 ⊆ univ.filter (fun t => π t = 1) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(Even.mem_lifts.mp ht).2⟩
  refine (sum_le_sum_of_subset sub).trans_eq ?_
  simp only [debt]
  rw [sum_comm,sum_congr rfl (fun x h => inner x (mem_filter.mp h).2)]
  simp only [fibre_sum π A y]
  have h := fibre_sum π A y (fun i => ∑ j, shortage w p i j * (line π A y).get j)
  rw [h,available]
  simp only [← sum_five,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

theorem charge_bound (π : G →* Two) (A B : G → Fin 5) (c : Charge) :
    (∑ t ∈ Even.lifts π 1, (c.weight.dot (columnRow A B t) - c.paid (pack π A) (pack π B))) ≤
      c.supply (pack π A) (pack π B) := by
  let w := c.weight
  have le (t : G) (ht : t ∈ Even.lifts π 1) :
      c.weight.dot (columnRow A B t) - c.paid (pack π A) (pack π B) ≤
        debt π A w c.one 1 t + debt π A w c.two other t +
          debt π B w c.three 1 t + debt π B w c.four other t := by
    have a := value_le π A w c.one 1 t
    have b := value_le π A w c.two other t
    have d := value_le π B w c.three 1 t
    have e := value_le π B w c.four other t
    simp only [(Even.mem_lifts.mp ht).2,mul_one] at a b d e
    rw [column_value π,Charge.paid]
    simp only [pack]
    change value π A w 1 t + value π A w other t +
      (value π B w 1 t + value π B w other t) - _ ≤ _
    omega
  refine (sum_le_sum le).trans ?_
  simp only [sum_add_distrib,Charge.supply,pack]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (debt_le _ _ _ _ _)
    (debt_le _ _ _ _ _)) (debt_le _ _ _ _ _)) (debt_le _ _ _ _ _)

end ConductorDescent.Interval.Pentad
