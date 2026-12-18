module

public import ConductorDescent.SmallNorm.ColumnSizes
import ConductorDescent.Interval.PrimeComparison
import ConductorDescent.Boundary.Splitting

/-!
# The deficit over the thirty-fifth roots

In the five-letter alphabet, equal sums have comparable multisets.
A deficient column leaves a whole pentagon in the difference. There
is only space for that pentagon, and it accounts for every ordinary
column. This also proves distinctness without a choice of basis.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {U V R : Multiset ℂ}

/-- The two cases needed in the forty-term bound. -/
@[expose]
def DeficitSize (U V : Multiset ℂ) : Prop :=
  (U.card = 1 ∧ V.card ≤ 30) ∨ (U.card = 2 ∧ V.card ≤ 20)

/-- The two lists have no repeated letter. A singleton on the first
side leaves a gap after the first possible length, twenty-four. -/
@[expose]
def DeficitShape (U V : Multiset ℂ) : Prop :=
  U.Nodup ∧ V.Nodup ∧ (U.card = 1 → V.card = 24 ∨ 28 ≤ V.card)

private theorem pentagon_difference (h : Deficit 5 U V) :
    ∃ R, U = V + R ∧ 5 ≤ R.card ∧ R.card ≠ 6 ∧ (R.card = 5 → R.Nodup) := by
  have prime : Nat.Prime 5 := by decide
  have le : V ≤ U := by
    rcases le_total V.card U.card with short | short
    · exact Interval.prime_containment prime h.right h.left short h.same.symm
    exact (h.missing (Interval.prime_containment prime h.left h.right short h.same)).elim
  obtain ⟨R, eq⟩ := exists_add_of_le le
  have pos : 0 < R.card := Multiset.card_pos.mpr fun e =>
    h.missing (by rw [eq, e, add_zero])
  refine ⟨R, eq, ?_⟩
  by_cases size : 6 < R.card
  · exact ⟨by omega, by omega, fun e => by omega⟩
  have letters : AllLetters 5 R := fun z hz =>
    h.left _ (Multiset.mem_of_le (le_add_self.trans_eq eq.symm) hz)
  have zero := h.same
  rw [eq, Multiset.sum_add] at zero
  have cyc := short_zero_cycles (by decide : Odd 5) (p := 5) prime.minFac_eq.symm R letters
    (by omega) (add_eq_left.mp zero)
  obtain ⟨p, a, pp, pd, ha, rfl⟩ := cyc.one_if_short pos (by rw [prime.minFac_eq]; omega)
  have e := (Nat.prime_dvd_prime_iff_eq pp prime).mp pd
  rw [card_cycleBag]
  exact ⟨e.ge, by omega, fun _ => Multiset.Nodup.map
    (cycle_entry_injective pp (letter_ne_zero (by decide : 5 ≠ 0) ha)) univ.nodup⟩

namespace Comparison

variable (C : Comparison 7 5 U V)

private theorem ordinary_equal (t : Fin 7) (plain : t ∈ ordinary C.F) :
    C.H t = C.H C.j := by
  have le := Interval.prime_containment (by decide : Nat.Prime 5) (C.h C.j)
    (C.h t) (C.short t plain) (C.same t plain).symm
  exact ((C.free t).exact le (C.same t plain).symm).symm

private theorem packed (size : DeficitSize U V)
    (eq : C.F C.i + C.H C.j = C.H C.i + R) (lo : 5 ≤ R.card) (ne : R.card ≠ 6) :
    C.H C.i = 0 ∧ R.card = 5 ∧ (U.card = 1 → (C.H C.j).card = 4) ∧
      ∀ t : Fin 7, t ≠ C.i → t ∉ ordinary C.F → C.H t = 0 := by
  have len := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_add] at len
  have := C.positive
  have := C.left_le
  have := C.many
  have := C.few
  have used := C.mass
  unfold DeficitSize at size
  have cases : (ordinary C.F).card = 5 ∨ (ordinary C.F).card = 6 := by omega
  constructor
  · apply Multiset.card_eq_zero.mp
    rcases cases with h | h <;> rw [h] at used <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rcases cases with h | h <;> rw [h] at used <;> omega
  · rcases cases with h | h <;> rw [h] at used <;> omega
  intro t diff other
  have space := C.extra t diff other
  have pair := C.left_pair t diff
  have nz : 0 < (C.F t).card := Multiset.card_pos.mpr fun e =>
    other (mem_filter.mpr ⟨mem_univ _, e⟩)
  apply Multiset.card_eq_zero.mp
  rcases cases with h | h <;> rw [h] at space <;> omega

include C in
/-- The lower comparison over five letters exhausts the available space. -/
theorem over_five (size : DeficitSize U V) : DeficitShape U V := by
  obtain ⟨R, eq, lo, ne, nodup⟩ := pentagon_difference C.lower
  obtain ⟨nil, five, width, rest⟩ := C.packed size eq lo ne
  have nd := nodup five
  rw [nil, zero_add] at eq
  rw [← eq, Multiset.nodup_add] at nd
  have prime : Nat.Prime 7 := by decide
  have cop : Nat.Coprime 7 5 := by decide
  refine ⟨C.left_nodup prime cop (by unfold DeficitSize at size; omega) nd.1, ?_, ?_⟩
  · apply columns_nodup prime (root_primitive 7 prime.ne_zero) cop C.right C.h
    intro t
    by_cases plain : t ∈ ordinary C.F
    · rw [C.ordinary_equal t plain]
      exact nd.2.1
    by_cases diff : t = C.i
    · simp [diff, nil]
    simp [rest t diff plain]
  intro one
  left
  have normal (t : Fin 7) (ht : t ∈ univ.erase C.i) : (C.H t).card = 4 := by
    have le := C.left_pair t (mem_erase.mp ht).1
    have := C.positive
    have empty : C.F t = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [C.ordinary_equal t (mem_filter.mpr ⟨mem_univ _, empty⟩), width one]
  rw [column_weight C.right, ← sum_erase_add _ _ (mem_univ C.i),
    sum_congr rfl normal, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, nil]
  rfl

end Comparison

end ConductorDescent.SmallNorm
