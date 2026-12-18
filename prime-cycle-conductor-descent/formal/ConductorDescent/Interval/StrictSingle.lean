module

public import ConductorDescent.Interval.StrictEvenRows
public import ConductorDescent.Interval.StrictLag
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictPossibilities

/-!
# One cycle beside a possible singleton

Even a single covered class with one site omitted forces
the corresponding prime length at each nonidentity lag.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {L : List ℕ}

theorem Single.options (s : Single k q A)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26) :
    q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
  have := s.length
  have bound : q ≤ 26 := by
    by_contra! big
    obtain rfl : q = 27 := by omega
    exact (by decide : ¬ Nat.Prime 27) s.prime
  have := primes s.prime (by omega) bound
  omega

theorem Single.cover (s : Single k q A) (d : q ∣ m) : Cover m 1 1 (rowBag A) := by
  obtain ⟨a, _, adj⟩ := s.form
  exact adj.cover (SmallNorm.labels_cycle s.prime d a)

theorem Triple.cover (s : Triple k q A) (d : 7 ∣ m) (qd : q ∣ m) :
    Cover m 3 1 (rowBag A) := by
  obtain ⟨X, adj, parts⟩ := s.form
  exact adj.cover (parts.labels (by decide) (by decide) s.prime d d qd)

theorem Single.minus (s : Single k q A) (n : q = Fintype.card G + 1) :
    rowSum A = -1 ∧ ∃ a ∈ roots k, rowBag (completedRow A) = cycleBag q a := by
  obtain ⟨a, ha, adj⟩ := s.form
  obtain ⟨neg, eq⟩ := adj.minus (by rwa [card_cycleBag])
  exact ⟨neg, a, ha, eq.symm⟩

theorem Triple.minus (s : Triple k q A) (n : 14 + q = Fintype.card G + 1) :
    rowSum A = -1 ∧ SmallNorm.Three k 7 7 q (rowBag (completedRow A)) := by
  obtain ⟨X, adj, parts⟩ := s.form
  obtain ⟨neg, rfl⟩ := adj.minus ((three_size parts).trans n)
  exact ⟨neg, parts⟩

theorem Triple.plus (s : Triple k q A) (n : 15 + q = Fintype.card G) :
    ∃ X, SmallNorm.Three k 7 7 q X ∧ rowBag A = {1} + X := by
  obtain ⟨X, adj, parts⟩ := s.form
  exact ⟨X, parts, (adj.plus (by rw [three_size parts]; omega)).2⟩

variable [Group G] {t : G}

theorem Single.present (s : Single k q A) (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26) (row : IsRow k A)
    (pack : Packing k (rowBag (correctedList A B t)) L)
    (size : L.sum = 2 * (Fintype.card G + 1)) : q ∈ L := by
  have := (six ko least pack hi size).1
  obtain ⟨x, mem, dv⟩ := (s.cover (dvd_refl _)).force ko.pos.ne' row pack (by omega)
  rwa [← (Nat.prime_dvd_prime_iff_eq (pack.part mem).1 s.prime).mp dv]

end ConductorDescent.Interval.Strict
