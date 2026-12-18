module

public import ConductorDescent.SmallNorm.SevenPartitions
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.Order27Lags
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.TraceTriple

/-!
# The last vanishing rows at order twenty-seven

Projection by seventeen would require a trace deficit greater than
the twenty-six nonidentity lags can supply. Projection by thirteen
requires at least twenty-five base cycles. Inverse lags then force
all twenty-six, leaving a vanishing sum of six letters.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k p q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

omit [Group G] in
private theorem projected_first (ho : Odd k) (first : Three k 7 7 13 (rowBag A)) :
    let U := rowSum (fun i => A i ^ 13)
    U * star U = 169 ∧ rowSum (fun i => A i ^ 17) = 0 := by
  obtain ⟨sd, a, ha, R, ⟨_, td, b, hb, c, hc, tail⟩, form⟩ := first
  have prime : Nat.Prime 7 := by decide
  rw [← row_power A 17, form, tail, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
    Multiset.sum_add, off_block prime sd ha (by decide), off_block prime sd hb (by decide),
    off_block (by decide) td hc (by decide), add_zero, add_zero]
  dsimp only
  rw [← row_power A 13, form, tail, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
    Multiset.sum_add, off_block prime sd ha (by decide), off_block prime sd hb (by decide),
    collapse (by decide), zero_add, zero_add, star_mul', star_natCast, mul_mul_mul_comm,
    unit_power ho.pos hc, mul_one]
  norm_num

private theorem projected_second (ho : Odd k) (least : 7 = k.minFac)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (pp : p.Prime) (qp : q.Prime) (diff : p ≠ q) (away : 7 ≠ q)
    (size : S.card = 3) (tail : Two k p q Y) (eq : rowBag B = seventhBag S + Y) :
    let V := rowSum (fun i => B i ^ q)
    ∃ E : Multiset ℂ, AllLetters k E ∧ E.card = 6 ∧ E.count 1 ≤ 2 ∧
      V * star V = 2 + (q : ℂ) ^ 2 + q * E.sum := by
  obtain ⟨pd, _, a, ha, b, hb, form⟩ := tail
  have sd : 7 ∣ k := by rw [least]; exact Nat.minFac_dvd k
  have two := (partner ho.pos pair zero).2
  change (rowBag B).sum * star (rowBag B).sum = 2 at two
  rw [eq, form, Multiset.sum_add, Multiset.sum_add, cycle_sum pp, cycle_sum qp,
    add_zero, add_zero] at two
  have d := projected_seventh qp away.symm two
  obtain ⟨E, he, len, count, sum⟩ := six_terms ho.pos sd size
    ((Nat.coprime_primes (by decide : Nat.Prime 7) qp).mpr away) hb
  refine ⟨E, he, len, count, ?_⟩
  rw [← row_power, eq, form, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
    Multiset.sum_add, off_block pp pd ha ((Nat.coprime_primes qp pp).mpr diff.symm),
    collapse qp, zero_add, star_add, star_mul', star_natCast, sum, star_mul', star_star]
  dsimp only at d
  linear_combination d + (q : ℂ) ^ 2 * unit_power ho.pos hb q

private theorem long_tail (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Three k 7 7 13 (rowBag A)) (size : S.card = 3)
    (tail : Two k 7 17 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  obtain ⟨X, hx, len, energy, _⟩ := lag_values ho.pos (A := A) (B := B) pair.1 pair.2.1
    ⟨13, n⟩ (by decide : Nat.Prime 17) 1 (seventeen_value ho least n pair tail eq)
  obtain ⟨E, he, mass, few, second⟩ := projected_second ho least pair zero
    (by decide) (by decide) (by decide) (by decide) size tail eq
  rw [n] at len
  refine trace_deficit ho.pos least hx len he mass few ?_
  rw [(projected_first ho first).2, zero_mul, second, n] at energy
  norm_num at energy
  linear_combination -energy / 17

private theorem short_tail (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Three k 7 7 13 (rowBag A)) (size : S.card = 3)
    (tail : Two k 11 13 Y) (eq : rowBag B = seventhBag S + Y) : False := by
  obtain ⟨X, hx, len, energy, bound, all⟩ := lag_values ho.pos (A := A) (B := B) pair.1 pair.2.1
    ⟨13, n⟩ (by decide : Nat.Prime 13) 0 (thirteen_value ho least n pair first tail eq)
  obtain ⟨E, he, mass, _, second⟩ := projected_second ho least pair zero
    (by decide) (by decide) (by decide) (by decide) size tail eq
  rw [n] at len
  rw [(projected_first ho first).1, second, n] at energy
  norm_num at energy
  have same : X.sum = 26 + E.sum := by linear_combination energy / 13
  have many := trace_many ho.pos least hx len he mass same
  have total : X.sum = 26 := by
    have h := all fun t ne => by
      by_contra diff
      have := bound t ne diff
      omega
    rw [n] at h
    norm_num at h
    exact h
  have van : E.sum = 0 := by linear_combination total - same
  have cyc := short_zero_cycles ho least E he (by omega) van
  exact no_short_cycles cyc (by omega) (by omega)

/-- No vanishing row at order twenty-seven when seven is the least prime. -/
theorem seven_at_27 (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨first, a, ha, S, part, Y, rest, eq⟩ := seven_partitions ho least n.le pair zero
  have size := card_rowBag A
  have h : Three k 7 7 13 (rowBag A) := by
    rcases first with h | h | h | h
    · have e := h.2
      rwa [size, n] at e
    all_goals omega
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card] at len
  have options := part.size
  rcases rest with r | r | r | r | ⟨card, tail | tail⟩
  · omega
  · omega
  · omega
  · omega
  · exact long_tail ho least n (phase_second ho.pos pair ha) zero h (by omega) tail eq
  exact short_tail ho least n (phase_second ho.pos pair ha) zero h (by omega) tail eq

end ConductorDescent.SmallNorm
