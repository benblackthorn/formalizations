module

public import ConductorDescent.SmallNorm.TernaryPopulation
import ConductorDescent.Interval.PowerImages

/-!
# The three possible lists of exterior directions

At a useful lag there is a single occurrence in each direction,
three in each direction, or a triangle with multiplicities
one, one, three and two. In the last case the two occurrences
have direction inverse to that of the three.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

open Boundary ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {t : G}

/-- Product count indexed by the power and the reference phase. -/
abbrev Tally := ℕ → ℂ → ℕ

/-- A nonidentity class modulo the fifteenth roots, distinct from its inverse. -/
structure Axis (x : ℂ) : Prop where
  nz : x ≠ 0
  far : x ^ 15 ≠ 1
  apart : x ^ 15 ≠ (x⁻¹) ^ 15

/-- The balance condition holds on each exterior axis of pooled size at most eight. -/
@[expose]
def Paired (P Q : Tally) :=
  ∀ q : ℂ, Axis q → P 15 q + Q 15 q ≤ 8 →
    Balance (P 15 q + Q 15 q) (P 5 q + Q 5 q)

/-- Each exterior axis occurs at most once and at least one is occupied. -/
structure Single (P : Tally) : Prop where
  small : ∀ q, Axis q → P 15 q ≤ 1
  present : ∃ q, Axis q ∧ P 15 q = 1

/-- The counts arise from three copies of a ratio and three copies of its inverse. -/
structure Double (P : Tally) (x : ℂ) : Prop where
  axis : Axis x
  count : ∀ n, n = 5 ∨ n = 15 → ∀ q, Axis q →
    P n q = 3 * (hit n q x + hit n q x⁻¹)

/-- Three ratios of product one with counts 1, 1, 3 and two copies of the last inverse. -/
structure Triangle (P : Tally) (x y z : ℂ) : Prop where
  left : Axis x
  right : Axis y
  long : Axis z
  product : x * y * z = 1
  count : ∀ n, n = 5 ∨ n = 15 → ∀ q, Axis q →
    P n q = hit n q x + hit n q y + 3 * hit n q z + 2 * hit n q z⁻¹

/-- One of the three possible exterior count patterns at a useful lag. -/
@[expose]
def Shape (P : Tally) :=
  Single P ∨ (∃ x, Double P x) ∨ ∃ x y z, Triangle P x y z

variable {P Q : Tally} {q x y z : ℂ} {k n : ℕ}

theorem paired (u : Uniform A B) (ne : t ≠ 1) :
    Paired (population A t) (population B t) :=
  fun _ h lim => u.balance ne h.nz h.far lim

theorem Paired.swap (h : Paired P Q) : Paired Q P := by
  intro q a lim
  rw [add_comm (Q 15 q), add_comm (Q 5 q)]
  exact h q a (by omega)

theorem Axis.inv (h : Axis x) : Axis x⁻¹ := by
  refine ⟨inv_ne_zero h.nz, ?_, ?_⟩
  · rw [inv_pow, Ne, inv_eq_one]
    exact h.far
  rw [inv_inv]
  exact h.apart.symm

theorem axis_of_odd (ho : Odd k) (mem : x ∈ roots k) (far : x ^ 15 ≠ 1) : Axis x := by
  have nz := letter_ne_zero ho.pos.ne' mem
  refine ⟨nz, far, fun eq => far ?_⟩
  have sq : (x ^ 15) ^ 2 = 1 := by
    rw [inv_pow] at eq
    rw [pow_two]
    exact (congrArg (x ^ 15 * ·) eq).trans (mul_inv_cancel₀ (pow_ne_zero _ nz))
  exact coprime_roots ho.coprime_two_left sq (letter_pow mem)

theorem hit_self (n : ℕ) (q : ℂ) : hit n q q = 1 := by simp [hit]

theorem hit_le (n : ℕ) (q x : ℂ) : hit n q x ≤ 1 := by unfold hit; split <;> decide

theorem hit_pos (e : x ^ n = q ^ n) : hit n q x = 1 := by simp [hit, e]

theorem hit_neg (e : x ^ n ≠ q ^ n) : hit n q x = 0 := by simp [hit, e]

theorem pos_of_hit (e : hit n q x = 1) : x ^ n = q ^ n := by simpa [hit] using e

theorem neg_of_hit (e : hit n q x = 0) : x ^ n ≠ q ^ n := by simpa [hit] using e

theorem fifteen_of_five (eq : x ^ 5 = q ^ 5) : x ^ 15 = q ^ 15 := by
  rw [show 15 = 5 * 3 from rfl, pow_mul, pow_mul q, eq]

theorem lift_ne (ne : x ^ 15 ≠ q ^ 15) : x ^ 5 ≠ q ^ 5 :=
  fun eq => ne (fifteen_of_five eq)

theorem hit_bound (x q : ℂ) : hit 5 q x ≤ hit 15 q x := by
  by_cases e : x ^ 15 = q ^ 15
  · rw [hit_pos e]
    exact hit_le _ _ _
  rw [hit_neg (lift_ne e)]
  exact Nat.zero_le _

theorem inv_eq (eq : x ^ 15 = q ^ 15) : (x⁻¹) ^ 15 = (q⁻¹) ^ 15 := by rw [inv_pow, inv_pow, eq]

theorem inv_cross (eq : x ^ 15 = (q⁻¹) ^ 15) : (x⁻¹) ^ 15 = q ^ 15 := by
  rw [inv_pow, eq, inv_pow, inv_inv]

theorem Double.multiplicity (d : Double P x) : P 15 x = 3 ∧ P 5 x = 3 := by
  rw [d.count 15 (.inr rfl) x d.axis, d.count 5 (.inl rfl) x d.axis, hit_self, hit_self,
    hit_neg d.axis.apart.symm, hit_neg (lift_ne d.axis.apart.symm)]
  decide

theorem Double.sizes (d : Double P x) (n : ℕ) (h : n = 5 ∨ n = 15) (a : Axis q) :
    P n q = 0 ∨ P n q = 3 := by
  have e : x ^ n ≠ (x⁻¹) ^ n := by
    rcases h with rfl | rfl
    · exact lift_ne d.axis.apart
    exact d.axis.apart
  rw [d.count n h q a, hit, hit]
  split_ifs <;> first | decide | exact (e (by solve_by_elim [Eq.trans, Eq.symm])).elim

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
