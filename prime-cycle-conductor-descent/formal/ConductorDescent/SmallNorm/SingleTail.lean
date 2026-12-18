module

public import ConductorDescent.SmallNorm.ForcedCycle
public import ConductorDescent.SmallNorm.SeventhProjection
import ConductorDescent.Boundary.Energy
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.Interval.ListCycles

/-!
# Companions with one full block above seven

Let the companion consist of the indicated seventh roots and one q-cycle
with q larger than seven. Raising the corrected list to the qth power
gives sum q at every nonidentity lag.
Removing the common term of size q squared leaves one of the two impossible
trace values for a rotation of the seventh-root sum.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {b : ℂ}

/-- Rephasing just the second row preserves membership in the pair set. -/
theorem phase_second (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G)
    {a : ℂ} (ha : a ∈ roots k) : (A, phase a B) ∈ legendrePairs k G := by
  refine ⟨pair.1, phase_row a ha B pair.2.1, ?_⟩
  intro t ne
  change autocorrelation A t + autocorrelation (phase a B) t = -2
  rw [autocorrelation_phase hk.ne' _ ha]
  exact pair.2.2 t ne

theorem cycles_zero {X : Multiset ℂ} (cyc : Cycles k X) : X.sum = 0 := by
  induction cyc with
  | nil => simp
  | cons r a rp _ _ _ ih => rw [Multiset.sum_add, cycle_sum rp, ih, add_zero]

theorem no_short_cycles {X : Multiset ℂ} (cyc : Cycles k X)
    (pos : 0 < X.card) (small : X.card < k.minFac) : False := by
  obtain ⟨r, _, rp, rd, _, eq⟩ := cyc.one_if_short pos (by omega)
  have := Nat.minFac_le_of_dvd rp.two_le rd
  rw [eq, card_cycleBag] at small
  omega

private theorem rotated_mem (sd : 7 ∣ k) (hb : b ∈ roots k) (q : ℕ) :
    ((seventhBag S).map (· ^ q)).sum * star (b ^ q) ∈ AddSubgroup.closure (roots k) := by
  rw [seventhBag, Multiset.map_map]
  change (∑ i ∈ S, (root 7 ^ i.val) ^ q) * star (b ^ q) ∈ _
  rw [Finset.sum_mul]
  exact AddSubgroup.sum_mem _ fun _ _ => AddSubgroup.subset_closure
    (letter_product_star (letter_pow (letter_pow (letter_of_dvd sd
      (root_primitive 7 (by decide)).pow_eq_one))) (letter_pow hb))

private theorem rotated_trace {d x : ℂ} (qp : q.Prime) (two : d * star d = 2)
    (unit : x * star x = 1) (j : ℕ) (size : j = 3 ∨ j = 4)
    (eq : (d + q * x) * star (d + q * x) = 2 + (↑(j + q - 1) : ℂ) * q) :
    d * star x + star (d * star x) = 2 ∨ d * star x + star (d * star x) = 3 := by
  rw [star_add, star_mul', star_natCast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at eq
  have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qp.ne_zero
  rw [star_mul', star_star]
  rcases size with rfl | rfl
  · left
    apply mul_left_cancel₀ nz
    push_cast at eq
    linear_combination eq - two - (q : ℂ) ^ 2 * unit
  right
  apply mul_left_cancel₀ nz
  push_cast at eq
  linear_combination eq - two - (q : ℂ) ^ 2 * unit

/-- Suppose the zero row and all corrected lists split into cycles. A single
full block of length above seven next to the three-set is impossible from least
prime five on. The same holds for the four-set from seven on. -/
theorem single_tail (ho : Odd k) (low : 5 ≤ k.minFac) (sd : 7 ∣ k)
    (enough : 7 ≤ k.minFac ∨ S.card = 3) (pair : (A, B) ∈ legendrePairs k G)
    (split : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    (first : Cycles k (rowBag A))
    (part : SeventhPart S) (qp : q.Prime) (large : 7 < q) (hb : b ∈ roots k)
    (eq : rowBag B = seventhBag S + cycleBag q b) : False := by
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, seventh_card, card_cycleBag] at len
  have cases := part.size
  have energy := forced_energy ho.pos pair split qp
    ⟨b ^ q, .inr (by rw [eq, powerCount_add, powerCount_cycle qp]; omega)⟩
    (by
      have := Nat.mul_le_mul_right (2 * q + 2 - Fintype.card G) low
      omega)
    (fun Y cy h => by
      obtain ⟨i, hi⟩ := cy.odd_of_short ho (by omega) (by omega)
      omega)
  have vanish := retained qp first (fun Y cy h => by
    rw [card_rowBag] at h
    exact no_short_cycles cy (by omega) (by omega))
  dsimp only at energy
  rw [← row_power, vanish, zero_mul, zero_add, ← row_power B, eq, Multiset.map_add,
    Multiset.sum_add, collapse qp, len] at energy
  have two := (partner ho.pos pair (cycles_zero first)).2
  change (rowBag B).sum * star (rowBag B).sum = 2 at two
  rw [eq, Multiset.sum_add, cycle_sum qp, add_zero] at two
  have d := projected_seventh qp large.ne' two
  have unit : b ^ q * star (b ^ q) = 1 := by
    rw [star_eq_inv ho.pos.ne' (letter_pow hb), mul_inv_cancel₀
      (pow_ne_zero q (letter_ne_zero ho.pos.ne' hb))]
  refine trace_obstruction ho (rotated_mem (S := S) sd hb q) ?_
    (rotated_trace qp d unit S.card cases energy)
  rw [star_mul', star_star, mul_mul_mul_comm, d, mul_comm (star _), unit, mul_one]

/-- A companion with a single full block larger than seven is impossible
through order 27 at least prime seven. -/
theorem exclude_single_tail (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G ≤ 27)
    (pair : (A, B) ∈ legendrePairs k G) (first : Cycles k (rowBag A))
    (part : SeventhPart S) (qp : q.Prime) (large : 7 < q) (hb : b ∈ roots k)
    (eq : rowBag B = seventhBag S + cycleBag q b) : False :=
  single_tail ho (by omega) (by rw [least]; exact Nat.minFac_dvd k) (.inl least.le) pair
    (fun _ ne => Interval.corrected_cycles ho least (.inr (.inr ⟨le_rfl, size⟩)) pair ne)
    first part qp large hb eq

end ConductorDescent.SmallNorm
