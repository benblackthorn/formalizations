module

public import ConductorDescent.SmallNorm.LagValues
public import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Interval.ListCycles

/-!
# Projected lags for the last two companions at twenty-seven

For a companion ending in a seventeen-cycle, remove one forced base
cycle at every nonidentity lag. In the other case there can be at most one
thirteen-cycle. In either case the residual value is zero or a letter.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {Y : Multiset ℂ}

private theorem residual (least : 7 = k.minFac) (cyc : Cycles k Y) (len : Y.card = 39) :
    ∃ z : ℂ, (z = 0 ∨ z ∈ roots k) ∧ (Y.map (· ^ 17)).sum = 17 * z := by
  have prime : Nat.Prime 17 := by decide
  rcases extract_cycle cyc 17 with ⟨a, ha, Z, tail, form⟩ | rest
  · have h := congrArg Multiset.card form
    rw [Multiset.card_add, card_cycleBag] at h
    have vanish := retained prime tail fun _ rem e =>
      no_short_cycles rem (by omega) (by omega)
    refine ⟨a ^ 17, .inr (letter_pow ha), ?_⟩
    rw [form, Multiset.map_add, Multiset.sum_add, vanish, add_zero, collapse prime]
    norm_num
  have vanish := rest.powered (u := 17)
    (fun _ rp _ ne => (Nat.coprime_primes prime rp).mpr ne.symm)
  exact ⟨0, .inl rfl, by rw [vanish, mul_zero]⟩

/-- A full seventeen-cycle in the second row forces a base cycle
and leaves room for at most one further seventeen-cycle. -/
theorem seventeen_value (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (tail : Two k 7 17 Y)
    (eq : rowBag B = seventhBag S + Y) (t : G) (ne : t ≠ 1) :
    lagValue 17 1 A B t = 0 ∨ lagValue 17 1 A B t ∈ roots k := by
  have cyc := Interval.corrected_cycles ho least (.inr (.inr ⟨le_rfl, n.le⟩)) pair ne
  have prime : Nat.Prime 17 := by decide
  rcases base_or_few ho.pos prime cyc with ⟨a, ha, R, rem, form⟩ | few
  · have h := congrArg Multiset.card form
    rw [corrected_length, n, Multiset.card_add, card_cycleBag] at h
    obtain ⟨z, hz, sum⟩ := residual least rem (by omega)
    have value : lagValue 17 1 A B t = z := by
      rw [lagValue, form, Multiset.map_add, Multiset.sum_add, collapse prime, ha, sum]
      push_cast
      ring
    rwa [value]
  obtain ⟨_, _, _, _, b, _, form⟩ := tail
  have low := overlap_bound ho.pos.ne' (A := B) pair.2.1 17 (b ^ 17) t
  rw [eq, form, powerCount_add, powerCount_add, powerCount_cycle prime] at low
  rw [corrected_length, corrected_count, ← least] at few
  omega

/-- With the other companion the outside lengths are too large, and
the partition into sevens, elevens and thirteens contains at most one thirteen. -/
theorem thirteen_value (ho : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (first : Three k 7 7 13 (rowBag A))
    (tail : Two k 11 13 Y) (eq : rowBag B = seventhBag S + Y) (t : G) (ne : t ≠ 1) :
    lagValue 13 0 A B t = 0 ∨ lagValue 13 0 A B t ∈ roots k := by
  have left : (powerImage 1001 (rowBag A)).card ≤ 3 :=
    first.labels (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have right : (powerImage 1001 (rowBag B)).card ≤ 3 := by
    rw [eq]
    exact extra_labels (by decide) (tail.labels (by decide) (by decide) (by decide) (by decide))
  have few := lag_labels ho.pos pair.1 pair.2.1 left right t
  have cyc := Interval.corrected_cycles ho least (.inr (.inr ⟨le_rfl, n.le⟩)) pair ne
  have lens := lengths_1001 ho.pos least cyc few
  have len : (rowBag (correctedList A B t)).card = 56 := by rw [corrected_length, n]
  obtain ⟨L, letters, _, bound, sum, _⟩ := projection_thirteen lens (.inr len)
  have value : lagValue 13 0 A B t = L.sum := by
    rw [lagValue, sum]
    push_cast
    ring
  have := bound len
  rw [value]
  rcases (show L.card = 0 ∨ L.card = 1 by omega) with nil | one
  · exact .inl (by rw [Multiset.card_eq_zero.mp nil, Multiset.sum_zero])
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp one
  exact .inr (by rw [Multiset.sum_singleton]; exact letters _ (by simp))

end ConductorDescent.SmallNorm
