module

public import ConductorDescent.Statements.NineteenProfiles
import ConductorDescent.Support.Nineteen.ProfileIdentities
import ConductorDescent.Interval.NineteenSteps

/-!
# Distance bounds at two and three steps
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset

variable {w v : Word} {D : Profiles} {t : Time}

private theorem cover_distances (w v : Word) (t : Time) :
    Interval.Nineteen.cost Interval.Nineteen.first (N w v t) = cost w v t 1 ∧
    Interval.Nineteen.cost Interval.Nineteen.second (N w v t) = cost w v t 2 ∧
    Interval.Nineteen.cost Interval.Nineteen.third (N w v t) =
      cost w v t 3 + 2 * N w v t 2 := by
  have first : ∀ d, Interval.Nineteen.first d = distance (d - 1) := by decide
  have second : ∀ d, Interval.Nineteen.second d = distance (d - 2) := by decide
  have third : ∀ d, Interval.Nineteen.third d =
      distance (d - 3) + (if d = 2 then 2 else 0) := by decide
  simp only [Interval.Nineteen.cost,cost,first,second,third,mul_add,mul_ite,mul_zero,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,true_and]
  rw [mul_comm (N w v t 2)]

private theorem distance_sum (h : Fits w v D) (ht : t ≠ 1) (a : Digit) :
    cost w v t a = (6 + 5 * distance (0 - a)) +
      7 * ((D t).map (fun d => distance (d - a))).sum := by
  have all : ∀ a : Digit, ∑ d, distance (d - a) = 6 := by decide +kernel
  have e := h.weighted ht (fun d => distance (d - a))
  simpa only [cost,all,smul_eq_mul] using e

private theorem symmetric_charge (U : Multiset Digit) (sym : Symmetric U) :
    16 + 7 * (U.map (fun d => distance (d - 3))).sum + 2 * (1 + 7 * U.count 2) = 60 := by
  have check : ∀ a b : Digit, a ≠ 0 → b ≠ 0 →
      let U : Multiset Digit := {a,-a,b,-b}
      16 + 7 * (U.map (fun d => distance (d - 3))).sum + 2 * (1 + 7 * U.count 2) = 60 := by
    decide +kernel
  obtain ⟨a,b,ha,hb,rfl⟩ := sym
  exact check a b ha hb

private theorem low_double (U : Multiset Digit) (shape : Symmetric U ∨ Asymmetric U)
    (low : 16 + 7 * (U.map (fun d => distance (d - 2))).sum ≤ 36) :
    U = {2,2,3,3} ∨ U = {2,2,2,4} := by
  rcases shape with ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩
  · left
    revert a b
    decide +kernel
  right
  revert a
  decide +kernel

end Order19

/-- Pointwise inequalities and their sums over both words, including the two
possible adjacent sums in the exceptional case of (24.4). -/
theorem three_step_inequalities_at_nineteen :
  (∀ x y z : Digit,
    distance (x + y - 2) ≤ distance (x - 1) + distance (y - 1) ∧
    (x + y + z = 2 → distance (x - 1) + distance (y - 1) + distance (z - 1) < 3 →
      ({x, y, z} : Multiset Digit) = {1, 1, 0} ∧ (x + y = 1 ∨ y + z = 1)) ∧
    distance (x + y + z - 3) + charge (x + y + z) 2 ≤
      distance (x - 1) + distance (y - 1) + distance (z - 1) +
        charge (x + y) 1 + charge (y + z) 1) ∧
  ∀ w v : Word, ∀ t, cost w v (t ^ 2) 2 ≤ 2 * cost w v t 1 ∧
    cost w v (t ^ 3) 3 + 2 * N w v (t ^ 3) 2 ≤ 3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 := by
  constructor
  · decide +kernel
  intro w v t
  have pair := Interval.Nineteen.costs w v t
  change Interval.Nineteen.cost _ (N w v (t ^ 2)) ≤ 2 * Interval.Nineteen.cost _ (N w v t) ∧
    Interval.Nineteen.cost _ (N w v (t ^ 3)) ≤
      3 * Interval.Nineteen.cost _ (N w v t) + 4 * N w v (t ^ 2) 1 at pair
  rw [(cover_distances w v (t ^ 2)).2.1,(cover_distances w v t).1,
    (cover_distances w v (t ^ 3)).2.2] at pair
  exact pair

theorem three_step_inequalities_at_nineteen_statement : ThreeStepInequalitiesAtNineteen :=
  three_step_inequalities_at_nineteen

/-- The two possible double-step profiles at a normalized asymmetric lag.
The three-step bound 58 is strictly less than the symmetric value 60. -/
theorem asymmetric_costs_at_nineteen :
  ∀ w v D, Fits w v D → ∀ t, t ≠ 1 →
    (Symmetric (D t) → cost w v t 3 + 2 * N w v t 2 = 60) ∧
    (D t = {1, 1, 1, 2} →
      cost w v t 1 = 18 ∧ cost w v (t ^ 2) 2 ≤ 36 ∧
      cost w v (t ^ 2) 2 = 16 + 7 * ((D (t ^ 2)).map (fun d => distance (d - 2))).sum ∧
      (D (t ^ 2) = {2, 2, 3, 3} ∨ D (t ^ 2) = {2, 2, 2, 4}) ∧
      N w v (t ^ 2) 1 = 1 ∧
      cost w v (t ^ 3) 3 + 2 * N w v (t ^ 3) 2 ≤ 3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 ∧
      3 * cost w v t 1 + 4 * N w v (t ^ 2) 1 = 58) := by
  intro w v D h t ht
  constructor
  · intro sym
    rw [distance_sum h ht, (h _ ht).2.2.2 _ (by decide)]
    exact symmetric_charge _ sym
  intro asym
  have init : cost w v t 1 = 18 := by
    rw [distance_sum h ht,asym]
    decide +kernel
  have pair := three_step_inequalities_at_nineteen.2 w v t
  have low : cost w v (t ^ 2) 2 ≤ 36 := by
    simpa only [init, show 2 * (18 : ℕ) = 36 by decide] using pair.1
  have sq := (h.bins.low_powers ht).1
  have e := distance_sum h sq 2
  have shape := (profile_shapes_at_nineteen.2 w v D h _ sq).2.1
  have select := low_double _ shape (e.symm.le.trans low)
  have count : N w v (t ^ 2) 1 = 1 := by
    rw [(h _ sq).2.2.2 _ (by decide)]
    rcases select with e | e <;> rw [e] <;> decide +kernel
  exact ⟨init,low,e,select,count,pair.2,by omega⟩

theorem asymmetric_costs_at_nineteen_statement : AsymmetricCostsAtNineteen :=
  asymmetric_costs_at_nineteen

end ConductorDescent.Statements
