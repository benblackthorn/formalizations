module

public import ConductorDescent.SmallNorm.FiveLengths
public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.SmallNorm.LargeCycleLabels
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.SeventhProjection
import ConductorDescent.SmallNorm.ResidualCycle
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.SingleTail

/-!
# A four-set next to an eleven- or thirteen-cycle

The nine-label bound makes every large cycle base. Projection then
forces the trace of a rotation of the four-set to be at least three,
which exceeds twice its modulus.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {X : Multiset ℂ} {S : Finset (Fin 7)} {b : ℂ}

private theorem too_large {d w E : ℂ} (qp : q.Prime) (two : d * star d = 2)
    (unit : w * star w = 1) (low : 0 ≤ E.re)
    (eq : (q : ℂ) * (E + ((q : ℂ) + 3)) =
      (d + (q : ℂ) * w) * star (d + (q : ℂ) * w) - 2) : False := by
  let z := d * star w
  have norm : z * star z = 2 := by
    rw [show z = d * star w from rfl, star_mul', star_star,
      mul_mul_mul_comm, two, mul_comm (star _), unit, mul_one]
  have tr : z + star z = E + 3 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr qp.ne_zero : (q : ℂ) ≠ 0)
    unfold z
    rw [star_mul', star_star]
    rw [star_add, star_mul', star_natCast] at eq
    linear_combination -eq - two - (q : ℂ) ^ 2 * unit
  have re := congrArg Complex.re tr
  have sq := congrArg Complex.re norm
  simp at re sq
  nlinarith [sq_nonneg z.im]

private theorem first_projection (qp : q.Prime) (high : 11 ≤ q) (first : FiveOdd k X) :
    Cycles k X ∧ (powerImage 35 X).card ≤ 3 ∧ (X.map (· ^ q)).sum = 0 := by
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have fc := (Nat.coprime_primes qp fp).mpr (by omega)
  have sc := (Nat.coprime_primes qp sp).mpr (by omega)
  have fd : 5 ∣ 35 := by decide
  have sd : 7 ∣ 35 := by decide
  rcases first with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨h.cycles fp fp fp, h.labels fp fp fp fd fd fd, h.vanish fp fp fp fc fc fc⟩
  · exact ⟨h.cycles fp fp sp, h.labels fp fp sp fd fd sd, h.vanish fp fp sp fc fc sc⟩
  exact ⟨h.cycles fp sp sp, h.labels fp sp sp fd sd sd, h.vanish fp sp sp fc sc sc⟩

private theorem positive_extra (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G ≤ 17) (len : Fintype.card G = q + 4)
    (pair : (A, B) ∈ legendrePairs k G) (few : (powerImage 35 (rowBag A)).card ≤ 3)
    (qp : q.Prime) (high : 11 ≤ q) (hb : b ∈ roots k)
    (eq : rowBag B = seventhBag S + cycleBag q b) (t : G) (ne : t ≠ 1) :
    0 ≤ (lagValue q 1 A B t).re := by
  obtain ⟨_, _, Y, form, zero | ⟨a, ha, val, Z, _, rest⟩⟩ :=
    forced_residue ho.pos pair qp (five_lags ho least (by omega) pair t ne)
      ⟨b ^ q, .inr (by rw [eq, powerCount_add, powerCount_cycle qp]; omega)⟩
      (by rw [← least]; omega) (by omega) (by omega)
  · rw [zero, Complex.zero_re]
  have sub : cycleBag q a ≤ rowBag (correctedList A B t) := by
    rw [form, rest]
    exact le_self_add.trans le_add_self
  rw [val, large_cycle_base ho.pos pair.1 pair.2.1 few hb qp high eq t ha sub, Complex.one_re]
  exact zero_le_one

/-- A companion with the four-set and one full large block cannot occur
opposite any of the vanishing triples through seventeen. -/
theorem exclude_large_tail (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G ≤ 17)
    (pair : (A, B) ∈ legendrePairs k G) (first : FiveOdd k (rowBag A))
    (four : S.card = 4) (qp : q.Prime) (high : 11 ≤ q)
    (hb : b ∈ roots k) (eq : rowBag B = seventhBag S + cycleBag q b) : False := by
  classical
  obtain ⟨cyc, few, vanish⟩ := first_projection qp high first
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card, four, card_cycleBag, add_comm] at len
  have low : 0 ≤ (∑ t ∈ univ.erase 1, lagValue q 1 A B t).re := by
    rw [Complex.re_sum]
    exact sum_nonneg fun t ht =>
      positive_extra ho least size len pair few qp high hb eq t (mem_erase.mp ht).1
  have two := (partner ho.pos pair (cycles_zero cyc)).2
  change (rowBag B).sum * star (rowBag B).sum = 2 at two
  rw [eq, Multiset.sum_add, cycle_sum qp, add_zero] at two
  have d := projected_seventh qp (by omega) two
  have total := lag_total ho.pos (A := A) (B := B) pair.1 pair.2.1 qp 1
  dsimp only at total
  rw [← row_power, vanish, zero_mul, zero_add, ← row_power B, eq, Multiset.map_add,
    Multiset.sum_add, collapse qp, len, Nat.cast_one, mul_one, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_one] at total
  push_cast at total
  apply too_large qp d (unit_power ho.pos hb q) low
  linear_combination total

end ConductorDescent.SmallNorm
