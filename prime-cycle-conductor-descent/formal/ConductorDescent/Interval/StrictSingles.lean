module

public import ConductorDescent.Interval.StrictSingle
public import ConductorDescent.Interval.StrictConclusion
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.ShortRows

/-!
# A single cycle in each adjusted row

If either sign were positive, its required length would be
two short of the completed length. There is room for only
two cycles in total and no larger counterweight.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem deficit (big : 13 ≤ q) (range : q ≤ r ∧ r ≤ q + 2) {i j : ℕ}
    (pos : 0 < i) (size : q * i + r * j = 2 * (q + 2)) : False := by
  have few : i + j ≤ 2 := by
    by_contra! bad
    have bound : q * 3 ≤ q * i + r * j := calc
      _ ≤ q * (i + j) := Nat.mul_le_mul_left q bad
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right j range.1) _
    omega
  rcases show (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) by omega with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem minus (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26)
    (pair : (A, B) ∈ legendrePairs k G) (l : Single k q A) (s : Single k r B) :
    q = Fintype.card G + 1 := by
  apply l.length.resolve_right
  intro eq
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨L, pack, size⟩ := lag_packing ko least hi pair ne
  have main := l.present ko least lo hi pair.1 pack size
  have cover := Cover.corrected (l.cover (dvd_mul_right q r)) (s.cover (dvd_mul_left r q))
    ko.pos.ne' pair.1 pair.2.1 t
  have rule (x) (mem : x ∈ L) : x = q ∨ x = r ∨ x = r := by
    obtain ⟨xp, xd, _⟩ := pack.part mem
    have := Nat.minFac_le_of_dvd xp.two_le xd
    have dv := (cover.limit ko.pos.ne' pack mem).resolve_right (by omega)
    rcases xp.dvd_mul.mp dv with d | d
    · exact .inl ((Nat.prime_dvd_prime_iff_eq xp l.prime).mp d)
    exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq xp s.prime).mp d))
  obtain ⟨i, j, a, sum, _, pos, _⟩ := totals rule
  have := s.length
  exact deficit (r := r) (by omega : 13 ≤ q) (by omega) (j := j + a) (pos main)
    (by rw [Nat.mul_add]; omega)

omit [Group G] in
private theorem single (ko : Odd k) (s : Single k q A) (n : q = Fintype.card G + 1) :
    SplitsIntoCycles 1 q (completedRow A) := by
  obtain ⟨a, ha, eq⟩ := (s.minus n).2
  have pack : Packing k (rowBag (completedRow A)) [q] := by
    rw [eq, ← add_zero (cycleBag q a)]
    exact .cons s.prime s.divides ha .nil
  exact pack.realize ko.pos.ne' s.prime (by simp) (by rw [Fintype.card_option]; omega)

theorem singles (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26)
    (pair : (A, B) ∈ legendrePairs k G) (l : Single k q A) (s : Single k r B) :
    Ready k A B := by
  have n := minus ko least lo hi pair l s
  obtain rfl : q = r := n.trans (minus ko least lo hi (swap_pair pair) s l).symm
  refine ⟨(l.minus n).1, (s.minus n).1, q, 1, l.prime, l.divides, by decide,
    single ko l n, single ko s n, fun t ne => ?_⟩
  obtain ⟨L, pack, _⟩ := lag_packing ko least hi pair ne
  have cover := Cover.corrected (l.cover (dvd_refl _)) (s.cover (dvd_refl _))
    ko.pos.ne' pair.1 pair.2.1 t
  refine pack.realize ko.pos.ne' l.prime (fun x mem => ?_) (by
    rw [Fintype.card_sum, Fintype.card_option]; omega)
  obtain ⟨xp, xd, _⟩ := pack.part mem
  have := Nat.minFac_le_of_dvd xp.two_le xd
  exact (Nat.prime_dvd_prime_iff_eq xp l.prime).mp ((cover.limit ko.pos.ne' pack mem).resolve_right
    (by omega))

end ConductorDescent.Interval.Strict
