module

public import ConductorDescent.SmallNorm.MarkedProjection
public import ConductorDescent.SmallNorm.SignedPeriod
import ConductorDescent.Interval.TriangleLists
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# A single coefficient for primes at least eleven at order ten

The repeated-layer case at eleven can contain two active
sublists only if both have length eleven. The one with both
corrections then cannot be an eleven-cycle. At the final
coprime layer, if all columns had length two, both eleventh-power
rows would have a nonidentity period.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {k m q : ℕ} {X : Multiset ℂ}

private theorem marked_eleven (ho : Odd k) (least : 3 = k.minFac)
    (legal : AllLetters k X) (zero : X.sum = 0) (size : X.card = 11)
    (marks : 2 ≤ X.count 1) : (X.map (· ^ 11)).sum = 0 := by
  have cyc := short_zero_cycles ho least X legal (by omega) zero
  rcases extract_cycle cyc 11 with ⟨a, ha, Y, _, eq⟩ | other
  · rw [eq, Multiset.card_add, card_cycleBag] at size
    have empty : Y = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [eq, empty, add_zero, Triangles.cycle_multiplicity (by decide)
      (letter_ne_zero ho.pos.ne' ha)] at marks
    split at marks <;> omega
  exact other.powered fun r rp _ ne =>
    (Nat.coprime_primes (by decide) rp).mpr (Ne.symm ne)

private theorem eleven_coefficient (ho : Odd k) (least : 3 = k.minFac)
    (legal : AllLetters k X) (zero : X.sum = 0) (size : X.card = 22)
    (marks : 2 ≤ X.count 1) (few : powerCount 11 1 X < 22)
    (mo : Odd m) (sub : AllLetters m X) : OneCoefficient m 11 X := by
  have qp : Nat.Prime 11 := by decide
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases dv : 11 ∣ m
    swap
    · have van := equal_powers mo.pos sub (Y := 0) (by simp [AllLetters])
        (by simpa using zero) (qp.coprime_iff_not_dvd.mpr dv)
      exact .inl (by simpa using van)
    obtain ⟨r, rfl⟩ := dv
    have ro := mo.of_dvd_nat (dvd_mul_left r 11)
    by_cases rep : 11 ∣ r
    swap
    · exact simple_marked ro.pos qp (qp.coprime_iff_not_dvd.mpr rep) sub zero size marks few
    obtain ⟨Y, Z, eq, lower, van, none⟩ := ProjectionSize.big_column ro.pos qp rep sub zero
    by_cases nil : Z = 0
    · rw [nil, add_zero] at eq
      rw [← eq] at lower
      exact (ih r (by have := ro.pos; omega) ro lower).lift (dvd_mul_left r 11)
    have miss : 1 ∉ Z := by
      intro hit
      have pos : 0 < powerCount 11 1 Z := Multiset.count_pos.mpr
        (Multiset.mem_map.mpr ⟨1, hit, one_pow _⟩)
      omega
    have start : 2 ≤ Y.count 1 := by
      rw [eq, Multiset.count_add, Multiset.count_eq_zero.mpr miss, add_zero] at marks
      exact marks
    have left := Multiset.count_le_card 1 Y
    have right := Multiset.card_pos.mpr nil
    rw [eq, Multiset.card_add] at size
    rw [eq, Multiset.sum_add, van, zero_add] at zero
    have rest : AllLetters (11 * r) Z :=
      fun z hz => sub z (by rw [eq]; exact Multiset.mem_add.mpr (.inr hz))
    have small : OneCoefficient (11 * r) 11 Y :=
      (strict_projection ro qp (by decide) lower van (by omega)).lift (dvd_mul_left r 11)
    have other := strict_projection mo qp (by decide) rest zero (by omega)
    unfold OneCoefficient at small other ⊢
    rw [eq, Multiset.map_add, Multiset.sum_add]
    by_cases y : (Y.map (· ^ 11)).sum = 0
    · rwa [y, zero_add]
    by_cases z : (Z.map (· ^ 11)).sum = 0
    · rwa [z, add_zero]
    have := (prime_projection ro qp (by decide) lower van (by omega)).start y
    have := (prime_projection mo qp (by decide) rest zero (by omega)).start z
    have old : AllLetters k Y :=
      fun a ha => legal a (by rw [eq]; exact Multiset.mem_add.mpr (.inl ha))
    exact (y (marked_eleven ho least old van (by omega) start)).elim

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem one_coefficient (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 10) (pair : (A, B) ∈ legendrePairs k G)
    (short : ShortRow k (rowBag A)) (qp : q.Prime) (large : 11 ≤ q)
    {t : G} (ne : t ≠ 1) : OneCoefficient k q (rowBag (correctedList A B t)) := by
  have row : IsRow k (correctedList A B t) := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have legal := letters_rowBag _ row
  have zero := corrected_zero pair ne
  have len : (rowBag (correctedList A B t)).card = 22 := by rw [corrected_length, size]
  by_cases eleven : q = 11
  swap
  · exact strict_projection ho qp (by omega) legal zero (by omega)
  subst q
  have two : 2 ≤ powerCount 1 1 (rowBag (correctedList A B t)) := by rw [corrected_count]; omega
  apply eleven_coefficient ho least legal zero len (by simpa [powerCount] using two) _ ho legal
  have drop : powerCount 11 1 (products t A) < 10 := by
    by_contra! full
    exact no_period ho.pos (fun i => letter_pow (pair.1 i)) short.power.unit ne
      (full_matches ho.pos pair.1 (size.trans_le full))
  have cap := powerCount_le 11 1 (products t B)
  have count : (products t B).card = 10 := by simp [products, size]
  rw [corrected_count]
  omega

end ConductorDescent.SmallNorm.Time.Ten
