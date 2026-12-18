module

public import ConductorDescent.SmallNorm.ExceptionalSlice
import ConductorDescent.SmallNorm.SixteenSlices
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.FourPowers
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.SevenBase
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Boundary.Slices

/-!
# Splitting through fifteen and the repeated case at sixteen

The bad singleton forces an eight-term slice and six one-term
slices. An exception found inside a larger alphabet must exhaust
the original list, since a nonempty vanishing complement needs
at least three terms. At weight sixteen a second obstruction
has no repetitions.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles Finset

variable {k : ℕ} {X : Multiset ℂ}

private theorem assemble_exception (Y : Fin 7 → Multiset ℂ) (a w : ℂ)
    (na : a ≠ 0) (hw : IsPrimitiveRoot w 7) (i : Fin 7)
    (slice : Y i = punctures 5 (puncture 3 a))
    (single : ∀ j ≠ i, Y j = {a}) :
    (∑ j, (Y j).map (fun z => (w ^ j.val) * z)) = exceptional (w ^ i.val * a) := by
  let t (j : Fin 7) := w ^ j.val * a
  have eq : (∑ j ∈ univ.erase i, ({t j} : Multiset ℂ)) = puncture 7 (t i) := by
    apply (Multiset.cons_inj_right (t i)).mp
    rw [recover_puncture (by decide), ← Multiset.singleton_add, add_comm,
      sum_erase_add _ _ (mem_univ i), Eight.cycle_by_power (by decide)
      (mul_ne_zero (pow_ne_zero i.val (hw.ne_zero (by decide))) na) na
      (by rw [mul_pow, pow_right_comm w, hw.pow_eq_one, one_pow, one_mul]),
      cycle_generator hw, Eight.row_array]
    exact sum_congr rfl fun j _ => by rw [mul_comm]
  rw [← sum_erase_add _ _ (mem_univ i), slice, scale_pair, exceptional, ← eq]
  exact congrArg (· + _) (sum_congr rfl fun j hj => by
    rw [single j (mem_erase.mp hj).1, Multiset.map_singleton])

private theorem common_through_sixteen (Y : Fin 7 → Multiset ℂ)
    (letters : ∀ i, AllLetters 15 (Y i)) (same : ∀ i j, (Y i).sum = (Y j).sum)
    (parts : X = ∑ i, (Y i).map (fun z => (root (7 * 15) ^ 15) ^ i.val * z))
    (small : X.card ≤ 16) (normal : ∀ a ≠ 0, X ≠ exceptional a)
    (repeated : X.card = 16 → ¬ X.Nodup) :
    ∃ u, ∀ i, Y u ≤ Y i := by
  obtain ⟨u, _, min⟩ := exists_min_image univ (fun i => (Y i).card) univ_nonempty
  let f := fun i => (Y i).card
  have mass : (∑ i, f i) = X.card := (weight_of_slices _ _ parts).symm
  have short (i) : f u ≤ f i := min i (mem_univ _)
  have low (i) : 6 * f u ≤ ∑ j ∈ univ.erase i, f j := by
    simpa [card_erase_of_mem (mem_univ i)] using
      sum_le_sum (s := univ.erase i) (fun j _ => short j)
  refine ⟨u, fun i => ?_⟩
  rw [← sum_erase_add _ _ (mem_univ i)] at mass
  have lim : 6 * f u + f i ≤ X.card := (Nat.add_le_add_right (low i) _).trans_eq mass
  by_cases empty : f u = 0
  · rw [Multiset.card_eq_zero.mp empty]
    exact zero_le
  by_cases two : 2 ≤ f u
  · have si := short i
    have pair : f u = 2 := by omega
    exact common_pair Y letters same parts small repeated pair (by
      intro j
      change 2 ≤ f j
      rw [← pair]
      exact short j) i
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show f u = 1 by omega)
  rw [ha, Multiset.singleton_le]
  by_contra miss
  have legal := letters u a (by simp [ha])
  have eq : (Y i).sum = a := by rw [same i u, ha, Multiset.sum_singleton]
  have slice := missing_fifteen legal (letters i) (by change f i ≤ _; omega) eq miss
  have eight : f i = 8 := by
    dsimp only [f]
    rw [slice, punctures_card (by decide), puncture_card (by decide)]
  have all (j) (ji : j ≠ i) : Y j = {a} := by
    have small' := singleton_length (by decide : Odd 15) (letters u) (letters j)
      (same u j) (by simp [ha])
    have hj := mem_erase.mpr ⟨ji, mem_univ j⟩
    rw [← sum_erase_add _ _ hj] at mass
    have lb : 5 * f u ≤ ∑ l ∈ (univ.erase i).erase j, f l := by
      simpa [card_erase_of_mem hj, card_erase_of_mem (mem_univ i)] using
        sum_le_sum (s := (univ.erase i).erase j) (fun l _ => short l)
    change f j = 1 ∨ 4 ≤ f j at small'
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp (show f j = 1 by omega)
    have sum := same j u
    rw [hb, ha, Multiset.sum_singleton, Multiset.sum_singleton] at sum
    rw [hb, sum]
  have hw := (root_primitive (7 * 15) (by decide)).pow (by decide)
    (by decide : 7 * 15 = 15 * 7)
  have nz := letter_ne_zero (by decide : 15 ≠ 0) legal
  exact normal _ (mul_ne_zero (pow_ne_zero _ (hw.ne_zero (by decide))) nz)
    (parts.trans (assemble_exception Y a _ nz hw i slice all))

private theorem scale_exception (b a : ℂ) :
    (exceptional a).map (b * ·) = exceptional (b * a) := by
  rw [exceptional, Multiset.map_add, scale_pair, scale_puncture (by decide), exceptional]

private theorem total_exception (ho : Odd k) (letters : AllLetters k X)
    (zero : X.sum = 0) (small : X.card ≤ 16) {a b : ℂ}
    (van : (exceptional a).sum = 0) (sub : (exceptional a).map (b * ·) ≤ X) :
    X = (exceptional a).map (b * ·) := by
  obtain ⟨Y, rfl⟩ := exists_add_of_le sub
  rw [Multiset.card_add, Multiset.card_map, exceptional_card] at small
  rw [Multiset.sum_add, Multiset.sum_map_mul_left, Multiset.map_id', van,
    mul_zero, zero_add] at zero
  have len := vanishing_length ho (X := Y)
    (fun z hz => letters z (Multiset.mem_add.mpr (.inr hz))) zero
  rw [Multiset.card_eq_zero.mp (show Y.card = 0 by omega), add_zero]

/-- Allow lists of size sixteen if a letter is repeated. -/
theorem split_sixteen (ho : Odd k) (dv : 3 ∣ k) (letters : AllLetters k X)
    (zero : X.sum = 0) (small : X.card ≤ 16) (normal : ∀ a ≠ 0, X ≠ exceptional a)
    (repeated : X.card = 16 → ¬ X.Nodup) :
    Cycles k X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    rcases split_factor ho dv with ⟨q, only⟩ | rfl | ⟨r, m, rp, rfl, md, choice⟩
    · exact Interval.cycles_of_two_primes ho.pos only letters zero
    · have seven := (by decide : Nat.Prime 7)
      have pos := (by decide : 0 < 15)
      obtain ⟨Y, parts, rows, same⟩ := split_coprime seven pos (by decide) letters zero
      obtain ⟨u, common⟩ := common_through_sixteen Y rows same parts small normal repeated
      rw [parts]
      exact Interval.assemble_slices seven pos Y rows same u common fun i _ le =>
        fifteen_split (fun z hz => rows i z (Multiset.mem_of_le le hz))
    have mo := ho.of_dvd_nat (Nat.dvd_mul_left m r)
    have lt : m < r * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt mo.pos
    have recurse (Y : Fin r → Multiset ℂ) (f : Fin r → ℂ) (nz : ∀ i, f i ≠ 0)
        (parts : X = ∑ i, (Y i).map (fun z => f i * z)) (rows : ∀ i, AllLetters m (Y i))
        (i) (Z : Multiset ℂ) (le : Z ≤ Y i) (van : Z.sum = 0) : Cycles m Z := by
      have sub : Z.map (fun z => f i * z) ≤ X := by
        rw [parts]
        exact (Multiset.map_le_map le).trans
          (single_le_sum (f := fun j => (Y j).map (fun z => f j * z))
            (fun _ _ => zero_le) (mem_univ i))
      have size := (Multiset.card_le_card sub).trans small
      rw [Multiset.card_map] at size
      refine lower m lt mo md (fun z hz => rows i z (Multiset.mem_of_le le hz)) van size ?_ ?_
      · rintro a na rfl
        apply normal (f i * a) (mul_ne_zero (nz i) na)
        have eq := total_exception ho letters zero small van sub
        rwa [scale_exception] at eq
      intro full nd
      have eq := Multiset.eq_of_le_of_card_le sub (by rw [Multiset.card_map, full]; exact small)
      have all := congrArg Multiset.card eq
      rw [Multiset.card_map, full] at all
      exact repeated all.symm (eq ▸ nd.map (mul_right_injective₀ (nz i)))
    have nz := (root_primitive (r * m) ho.pos.ne').ne_zero ho.pos.ne'
    by_cases repeated : r ∣ m
    · obtain ⟨Y, parts, rows, all⟩ := split_repeated rp mo.pos repeated letters zero
      have again := recurse Y (fun i => root (r * m) ^ i.val)
        (fun _ => pow_ne_zero _ nz) parts rows
      rw [parts]
      simpa only [pow_one] using lift_cycles (a := 1) rp.pos mo.pos Y
        (fun i => again i _ le_rfl (all i))
    have cop := rp.coprime_iff_not_dvd.mpr repeated
    obtain ⟨Y, parts, rows, same⟩ := split_coprime rp mo.pos cop letters zero
    obtain ⟨u, sub⟩ := common_large mo md rp (choice.resolve_left repeated) cop Y rows same
      parts (by omega) (by omega)
    have again := recurse Y (fun i => (root (r * m) ^ m) ^ i.val)
      (fun _ => pow_ne_zero _ (pow_ne_zero _ nz)) parts rows
    rw [parts]
    exact Interval.assemble_slices rp mo.pos Y rows same u sub again

/-- With no repetitions required, the exception at fourteen is the only
obstruction through fifteen. -/
theorem normal_split (ho : Odd k) (dv : 3 ∣ k) (letters : AllLetters k X)
    (zero : X.sum = 0) (small : X.card ≤ 15) (normal : ∀ a ≠ 0, X ≠ exceptional a) :
    Cycles k X :=
  split_sixteen ho dv letters zero (by omega) normal (by omega)

end ConductorDescent.SmallNorm
