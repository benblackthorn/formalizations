module

public import ConductorDescent.Interval.StrictSingle
import ConductorDescent.Interval.StrictOutside
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.Interval.StrictPossibilities

/-!
# The last two even lag weights

Work uniformly at the power one thousand and one. Seventeen
could then occur only with two positive rows at order twenty-six.
In that case the power seventy-seven rules out a simultaneous
thirteen, and the other lengths do not sum to fifty-four.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
theorem shape (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (h : Triple k q A) :
    (q = 11 ∧ Fintype.card G = 24) ∨ (q = 11 ∧ Fintype.card G = 26) ∨
      (q = 13 ∧ Fintype.card G = 26) := by
  have := h.length
  have := h.choices
  omega

omit [Group G] in
private theorem cover (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (h : Triple k q A) :
    ∃ e, Cover 1001 3 e (rowBag A) ∧ (e = 0 ∨ (e = 1 ∧ q = 11 ∧ Fintype.card G = 26)) := by
  have := shape n h
  have dv : q ∣ 1001 := by rcases show q = 11 ∨ q = 13 by omega with rfl | rfl <;> decide
  rcases h.length with neg | pos
  · have parts := (h.minus neg).2
    exact ⟨0, completed_cover (parts.labels (by decide) (by decide) h.prime
      (by decide) (by decide) dv), .inl rfl⟩
  exact ⟨1, h.cover (by decide) dv, .inr (by omega)⟩

theorem factors {x : ℕ} (xp : x.Prime) (d : x ∣ 1001) : x = 7 ∨ x = 11 ∨ x = 13 := by
  rcases xp.dvd_mul.mp (show x ∣ 7 * (11 * 13) from d) with a | b
  · exact .inl ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp a)
  rcases xp.dvd_mul.mp b with l | u
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp l))
  exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp u))

private theorem no_seventeen {L} {X} (hk : k ≠ 0) (least : 7 = k.minFac)
    (cap : Cover 77 13 4 X) (pack : Packing k X L) (size : L.sum = 54) (mem : 17 ∈ L) : False := by
  have rule (x) (hx : x ∈ L) : x = 17 ∨ x = 7 ∨ x = 11 := by
    by_cases d : x ∣ 77
    · have p := (pack.part hx).1
      rcases p.dvd_mul.mp (show x ∣ 7 * 11 from d) with a | b
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq p (by decide)).mp a))
      exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq p (by decide)).mp b))
    exact .inl (cap.outside hk least (by decide) (by decide) pack hx d mem (by decide))
  obtain ⟨i, j, a, sum, _, pos, _⟩ := totals rule
  have := pos mem
  rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl <;> omega

theorem packing (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k q A) (s : Triple k r B)
    {t : G} (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ ∀ x ∈ L, x ∣ 1001 := by
  obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
  obtain ⟨e, left, u⟩ := cover n l
  obtain ⟨f, right, v⟩ := cover n s
  have all := left.corrected right ko.pos.ne' pair.1 pair.2.1 t
  refine ⟨L, pack, fun x mem => ?_⟩
  rcases all.limit ko.pos.ne' pack mem with d | small
  · exact d
  obtain ⟨xp, xd, _⟩ := pack.part mem
  have := Nat.minFac_le_of_dvd xp.two_le xd
  have := primes xp (by omega) (by omega)
  rcases show x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 by omega with h | h | h | h
  · subst x
    decide
  · subst x
    decide
  · subst x
    decide
  obtain ⟨rfl, rfl, h26⟩ : q = 11 ∧ r = 11 ∧ Fintype.card G = 26 := by omega
  exact False.elim <| no_seventeen ko.pos.ne' least
    (Cover.corrected (l.cover (by decide) (by decide)) (s.cover (by decide) (by decide))
      ko.pos.ne' pair.1 pair.2.1 t) pack (by omega) (h ▸ mem)

end ConductorDescent.Interval.Last
