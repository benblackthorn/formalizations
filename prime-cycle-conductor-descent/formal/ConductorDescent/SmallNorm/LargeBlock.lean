module

public import ConductorDescent.SmallNorm.ResidualCycle
import ConductorDescent.SmallNorm.FourOnes
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.BlockLabels

/-!
# A pentagon next to a large block

At least prime five and order at most eighteen, a pentagon together
with a q-cycle for q at least eleven forces a base q-cycle at each
nonidentity lag. If the companion retains its energy, the residual
q-cycle values must sum to minus four. This needs sixteen lags.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
theorem projected_block {p : ℕ} (hk : 0 < k) (pp : p.Prime) (qp : q.Prime)
    (cop : q.Coprime p) (first : Two k p q (rowBag A)) :
    let U := rowSum (fun i => A i ^ q)
    U * star U = (q : ℂ) ^ 2 := by
  obtain ⟨pd, _, a, ha, b, hb, eq⟩ := first
  dsimp only
  rw [← row_power, eq, Multiset.map_add, Multiset.sum_add, off_block pp pd ha cop, zero_add,
    collapse qp, star_mul', star_natCast, mul_mul_mul_comm, unit_power hk hb q, mul_one, pow_two]

theorem block_residue (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 18)
    (pair : (A, B) ∈ legendrePairs k G) (qp : q.Prime) (big : 11 ≤ q)
    (first : Two k 5 q (rowBag A)) (t : G) (ne : t ≠ 1) :
    Residue k q (rowBag (correctedList A B t)) (lagValue q 1 A B t) := by
  obtain ⟨_, _, a, _, b, _, form⟩ := first
  have len := congrArg Multiset.card form
  rw [card_rowBag, Multiset.card_add, card_cycleBag, card_cycleBag] at len
  have notTwelve : q ≠ 12 := fun h => (by decide : ¬Nat.Prime 12) (h ▸ qp)
  exact forced_residue ho.pos pair qp (five_lags ho least (by omega) pair t ne)
    ⟨b ^ q, .inl (by rw [form, powerCount_add, powerCount_cycle qp]; omega)⟩
    (by rw [← least]; omega) (by omega) (by omega)

/-- Exactly sixteen shifts have an additional q-cycle, and the projected
labels of all those cycles are primitive fifth roots. -/
theorem large_block [DecidableEq G] (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G ≤ 18) (pair : (A, B) ∈ legendrePairs k G)
    (qp : q.Prime) (big : 11 ≤ q) (first : Two k 5 q (rowBag A))
    (second : ((rowBag B).map (· ^ q)).sum * star ((rowBag B).map (· ^ q)).sum = 2) :
    let f := lagValue q 1 A B
    let T := (univ.erase 1).filter fun t => f t ≠ 0
    T.card = 16 ∧ ∀ t ∈ T, f t ≠ 1 ∧ f t ^ 5 = 1 := by
  have res := block_residue ho least size pair qp big first
  have firstSum := projected_block ho.pos (by decide)
    qp ((Nat.coprime_primes qp (by decide)).mpr (by omega)) first
  obtain ⟨_, _, a, _, b, _, form⟩ := first
  have len := congrArg Multiset.card form
  rw [card_rowBag, Multiset.card_add, card_cycleBag, card_cycleBag] at len
  have total := lag_total ho.pos (A := A) (B := B) pair.1 pair.2.1 qp 1
  dsimp only at total firstSum
  rw [firstSum, ← row_power B, second, len, Nat.cast_one, mul_one,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at total
  refine four_at_lags ho least size (lagValue q 1 A B) (fun t ne => (res t ne).letter) ?_
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr qp.ne_zero : (q : ℂ) ≠ 0)
  push_cast at total
  linear_combination total

end ConductorDescent.SmallNorm
