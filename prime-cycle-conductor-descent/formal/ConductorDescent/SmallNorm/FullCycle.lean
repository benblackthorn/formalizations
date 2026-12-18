module

public import ConductorDescent.Boundary.Splitting
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Applications.ProjectedCycles
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.ListCycles

/-!
# A vanishing row containing a single full cycle

At order q a corrected list has length 2(q+1). Two q-cycles would
leave two terms, too few for a further odd prime cycle. Projecting by q bounds the pooled energy by
two plus q times q−1, while the single block alone has energy q squared.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k p q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- A full cycle cannot occupy an entire row if the corrected lists split. -/
theorem exclude_full_cycle (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G)
    (split : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    (qp : q.Prime) (qd : q ∣ k) {a : ℂ} (ha : a ∈ roots k) (eq : rowBag A = cycleBag q a) :
    False := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, card_cycleBag] at len
  have low (r : ℕ) (rp : r.Prime) (rd : r ∣ k) : 3 ≤ r := by
    obtain ⟨i, hi⟩ := ho.of_dvd_nat rd
    have := rp.two_le
    omega
  have large := low q qp qd
  have bound (t : G) (ne : t ≠ 1) :
      ‖((rowBag (correctedList A B t)).map (· ^ q)).sum‖ ≤ (q : ℝ) := by
    obtain ⟨d, hd, hu⟩ := projected_bound ho.pos low qp (split t ne)
    rw [Interval.corrected_length, len] at hd
    have one : d ≤ 1 := by
      by_contra! h
      by_cases e : d = 2
      · rw [e] at hd
        omega
      have := Nat.mul_le_mul_left q (show 3 ≤ d by omega)
      omega
    simpa only [Nat.cast_one, mul_one] using hu.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr one) (Nat.cast_nonneg q))
  have constant (i : G) : A i ^ q = a ^ q := by
    apply cycle_power qp
    rw [← eq]
    exact Multiset.mem_map_of_mem A (Finset.mem_univ_val _)
  have first : ‖rowSum (fun i => A i ^ q)‖ = (q : ℝ) := by
    simp only [rowSum, constant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
      norm_pow, Complex.norm_natCast, Complex.norm_eq_one_of_pow_eq_one ha ho.pos.ne',
      one_pow, mul_one, len]
  have energy := projected_energy ho.pos pair.1 pair.2.1 _ bound
  rw [first, len, Nat.cast_sub (by omega), Nat.cast_one] at energy
  have : (3 : ℝ) ≤ q := by exact_mod_cast large
  nlinarith [sq_nonneg ‖rowSum (fun i => B i ^ q)‖]

end ConductorDescent.SmallNorm
