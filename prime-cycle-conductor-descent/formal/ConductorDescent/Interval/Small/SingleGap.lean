module

public import ConductorDescent.Interval.StrictSingle
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.SmallNorm.ForcedCycle
import ConductorDescent.Interval.PackSize

/-!
# Four uncovered products cannot supply the remaining cycles
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

private theorem gap (ko : Odd k) (low : 3 ≤ k.minFac) (qp : q.Prime) (rp : r.Prime)
    (qd : q ∣ k) (big : 5 ≤ q) (range : r = q ∨ r = q + 2)
    (cy : Cycles k Y) (size : Y.card = q + 4) (inside : Cover (q * r) 1 4 Y) :
    False := by
  obtain ⟨M, pack⟩ := lengths cy
  obtain ⟨bound, ⟨i, odd⟩, save⟩ := pack.reserve ko rfl
  have len := pack.total.trans size
  have few := (Nat.mul_le_mul_right M.length low).trans bound
  have hit : ∃ x ∈ M, x ∣ q * r := by
    by_contra! free
    obtain ⟨D, one, mass⟩ := inside
    have lim : Strict.mass (q * r) D Y ≤ D.card * M.length := by
      rw [Strict.mass, ← smul_eq_mul D.card M.length, ← sum_const]
      exact sum_le_sum fun z _ => pack.power_le ko.pos.ne' free z
    have := lim.trans (Nat.mul_le_mul_right M.length one)
    omega
  obtain ⟨x, mem, div⟩ := hit
  have xp := (pack.part mem).1
  have opts : x = q ∨ x = r :=
    (xp.dvd_mul.mp div).imp (Nat.prime_dvd_prime_iff_eq xp qp).mp
      (Nat.prime_dvd_prime_iff_eq xp rp).mp
  have := save x mem
  have : M.length < 3 := by
    by_contra! hl
    have := Nat.mul_le_mul_left k.minFac hl
    omega
  obtain ⟨j, par⟩ := ko.of_dvd_nat qd
  have length : M.length = 1 := by omega
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp length
  simp only [List.mem_singleton] at mem
  simp only [List.sum_singleton] at len
  omega

variable [Group G] {t : G}

theorem no_short_single (ko : Odd k) (low : 3 ≤ k.minFac) (n : 6 ≤ Fintype.card G)
    (pair : (A, B) ∈ legendrePairs k G) (l : Single k q A) (s : Single k r B)
    (cy : Cycles k (rowBag (correctedList A B t))) (pos : q + 1 = Fintype.card G) : False := by
  obtain ⟨a, _, adj⟩ := l.form
  have eq := (adj.plus (by rwa [card_cycleBag])).2
  have lo := overlap_bound ko.pos.ne' (A := A) pair.1 q (a ^ q) t
  rw [eq, powerCount_add, powerCount_cycle l.prime] at lo
  rcases base_or_few ko.pos l.prime cy with ⟨b, _, Y, rem, parts⟩ | few
  · have cover : Cover (q * r) 1 4 (rowBag (correctedList A B t)) :=
      Cover.corrected (l.cover (dvd_mul_right q r)) (s.cover (dvd_mul_left r q))
        ko.pos.ne' pair.1 pair.2.1 t
    have sz := congrArg Multiset.card parts
    rw [corrected_length, Multiset.card_add, card_cycleBag] at sz
    have := s.length
    exact gap ko low l.prime s.prime l.divides (by omega) (by omega)
      rem (by omega) (cover.sub (by rw [parts]; exact le_add_self))
  rw [corrected_count, corrected_length] at few
  have := (Nat.mul_le_mul_right _ low).trans few
  omega

end ConductorDescent.Interval.Small
