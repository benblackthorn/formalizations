module

public import ConductorDescent.Interval.LabelsEnergy

/-!
# No full slot in one fibre when labels are distinct

Sum the within-slot identity over all lags in the kernel. Comparing
with the lower bound for one concentrated slot would require the
prime to be at most six.
-/

public section

namespace ConductorDescent.Interval.Labels

universe u v

open Boundary Finset
open scoped Classical

variable {k p j : ℕ} {G : Type u} [Group G] [Fintype G] {W V : G → ℂ}
  {A : Marked k p (Fin 3) W} {B : Marked k p (Fin 3) V}
  {H : Type v} [Group H] [Fintype H] (π : G →* H)

private theorem sum_identity (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (x : Distinct A) (y : Distinct B) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t)) :
    squares π A.slots + squares π B.slots + population π univ 1 * 2 =
      population π univ 1 * (2 * p) + 6 * p := by
  have step (t : G) :
      within A.slots t + within B.slots t + 2 = 2 * p + if t = 1 then 6 * p else 0 := by
    by_cases ne : t = 1
    · rw [ne, one, one, ite_eq_left rfl]; omega
    rw [ite_eq_right ne, add_zero]
    exact within_total A B (by omega) x y l r ne (cyc t ne)
  have all := sum_congr (s₁ := univ.filter fun t => π t = 1) rfl (fun t _ => step t)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, kernel, kernel,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at all
  simpa only [population, sum_ite_eq', mem_filter, mem_univ, map_one, and_self,
    ↓reduceIte] using all

private theorem impossible {m q X Y : ℕ} (lo : 11 ≤ p) (large : 1 < q)
    (order : q * m + 1 = 4 * p)
    (left : (p - 1) ^ 2 + (q * p ^ 2 + 2 * p ^ 2) ≤ q * X)
    (right : (p - 1) ^ 2 + 3 * p ^ 2 ≤ q * Y)
    (total : X + Y + m * 2 = m * (2 * p) + 6 * p) : False := by
  have pos : 0 < p ^ 2 - 6 * p := Nat.sub_pos_of_lt (by nlinarith)
  have diff := Nat.mul_pos (Nat.sub_pos_of_lt large) pos
  have e : p - 1 + 1 = p := by omega
  have a := Nat.sub_add_cancel (by omega : 1 ≤ q)
  have b := Nat.sub_add_cancel (show 6 * p ≤ p ^ 2 from by nlinarith)
  nlinarith only [congrArg (q * ·) total, left, right, order,
    congrArg (p * ·) order, congrArg (fun z => z ^ 2) e, e, diff,
    congrArg (· * (p ^ 2 - 6 * p)) a, congrArg (q * ·) b, b]

/-- With distinct slot labels in each row, no full slot projects to a single
point of a nontrivial quotient. -/
theorem no_full [Nontrivial H] (lo : 11 ≤ p) (n : Fintype.card G = 4 * p - 1)
    (x : Distinct A) (y : Distinct B) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j p (correctedList W V t))
    (onto : Function.Surjective π) (i : Fin 3) (z : H) :
    population π (A.slots.sites (some i)) z ≠ p := by
  intro eq
  have order := card_quotient onto
  exact impossible lo Fintype.one_lt_card (by omega)
    (concentrated π A.slots (by omega) i eq) (minimum π B.slots (by omega))
    (sum_identity π lo n x y l r cyc)

end ConductorDescent.Interval.Labels
