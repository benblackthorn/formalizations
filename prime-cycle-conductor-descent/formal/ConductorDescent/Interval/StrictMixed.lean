module

public import ConductorDescent.Interval.StrictSingle
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.Interval.StrictRatios

/-!
# One single cycle opposite three blocks

The only orders to check are twenty, twenty-two and
twenty-four. Besides the forced large length, the lag
can use only sevens and elevens. Only two twenty-threes
at order twenty-two fit, leaving no room in the lag for
the seven-cycle forced by the companion.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem mixed (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26)
    (pair : (A, B) ∈ legendrePairs k G) (s : Single k q A) (h : Triple k r B) : False := by
  have := s.length
  have := s.options lo hi
  have := h.length
  have := h.choices
  have d : r ∣ 77 := by
    rcases show r = 7 ∨ r = 11 by omega with rfl | rfl <;> decide
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨L, pack, size⟩ := lag_packing ko least hi pair ne
  have main := s.present ko least lo hi pair.1 pack size
  have cover := Cover.corrected (s.cover (dvd_mul_right q 77))
    (h.cover (dvd_mul_of_dvd_right (by decide) q) (dvd_mul_of_dvd_right d q))
    ko.pos.ne' pair.1 pair.2.1 t
  have rule (x) (mem : x ∈ L) : x = q ∨ x = 7 ∨ x = 11 := by
    obtain ⟨xp, xd, _⟩ := pack.part mem
    rcases cover.limit ko.pos.ne' pack mem with dv | small
    · rcases xp.dvd_mul.mp dv with l | u
      · exact .inl ((Nat.prime_dvd_prime_iff_eq xp s.prime).mp l)
      rcases xp.dvd_mul.mp (show x ∣ 7 * 11 from u) with l | u
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp l))
      exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp u))
    have := next least xp xd
    omega
  obtain ⟨i, j, a, sum, len, pos, seven, _⟩ := totals rule
  have := pos main
  have remain : q = 23 ∧ r = 7 ∧ Fintype.card G = 22 ∧ L.length = 2 ∧ j = 0 := by
    have small : a = 0 ∨ a = 1 ∨ a = 2 := by
      rcases show q = 19 ∨ q = 23 by omega with rfl | rfl <;> omega
    rcases show q = 19 ∨ q = 23 by omega with rfl | rfl <;>
      rcases small with rfl | rfl | rfl <;> omega
  obtain ⟨rfl, rfl, n, count, rfl⟩ := remain
  obtain ⟨x, hx, dv⟩ := (h.cover (dvd_refl _) (dvd_refl _)).force ko.pos.ne'
    pair.2.1 (reverse pack) (by omega)
  have eq := (Nat.prime_dvd_prime_iff_eq (pack.part hx).1 (by decide)).mp dv
  subst x
  have := seven hx
  omega

end ConductorDescent.Interval.Strict
