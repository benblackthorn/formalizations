module

public import ConductorDescent.Interval.StrictDouble
public import ConductorDescent.Interval.PackSplit
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.SmallNorm.Forty

/-!
# Lengths five and seven at orders eleven and thirteen
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

theorem small_primes (qp : q.Prime) (lo : 5 ≤ q) (hi : q ≤ 13) :
    q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  interval_cases q <;> revert qp <;> decide

theorem short_row (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 11 ∨ Fintype.card G = 13) (row : IsRow k A)
    (s : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ q r, Double k q r A ∧ (q = 5 ∨ q = 7) ∧ (r = 5 ∨ r = 7) := by
  have odd : Odd (Fintype.card G) := ⟨Fintype.card G / 2, by omega⟩
  obtain ⟨q, r, d⟩ := double_of_bound ko least (by decide) (by omega) (by omega) (by omega)
    odd row s
  have := d.lower least
  have := d.sorted
  have := d.total
  have := small_primes d.left (by omega) (by omega)
  have := small_primes d.right (by omega) (by omega)
  exact ⟨q, r, d, by omega, by omega⟩

theorem cover35 (d : Double k q r A) (l : q = 5 ∨ q = 7) (h : r = 5 ∨ r = 7) :
    Cover 35 2 1 (rowBag A) := by
  rcases l with rfl | rfl <;> rcases h with rfl | rfl <;> exact d.cover (by decide) (by decide)

variable [Group G]

theorem lag35 (ko : Odd k) (least : 5 = k.minFac) (hi : Fintype.card G ≤ 19)
    (pair : (A, B) ∈ legendrePairs k G)
    (left : Cover 35 2 1 (rowBag A)) (right : Cover 35 2 1 (rowBag B)) (t : G) (ne : t ≠ 1) :
    ∃ S T, rowBag (correctedList A B t) = S + T ∧ Uniform k 5 S ∧ Uniform k 7 T := by
  obtain ⟨L, pack⟩ := lengths (five_lags ko least hi pair t ne)
  have cover : Cover 35 5 4 (rowBag (correctedList A B t)) :=
    left.corrected right ko.pos.ne' pair.1 pair.2.1 t
  refine split_pack pack ?_
  intro x hx
  obtain ⟨xp, xd, _⟩ := pack.part hx
  rcases cover.limit ko.pos.ne' pack hx with dv | low
  · rcases xp.dvd_mul.mp (show x ∣ 5 * 7 from dv) with d | d
    · exact .inl ((Nat.prime_dvd_prime_iff_eq xp (by decide : Nat.Prime 5)).mp d)
    exact .inr ((Nat.prime_dvd_prime_iff_eq xp (by decide : Nat.Prime 7)).mp d)
  have := small_primes xp (least.trans_le (Nat.minFac_le_of_dvd xp.two_le xd)) (by omega)
  omega

end ConductorDescent.Interval.Small
