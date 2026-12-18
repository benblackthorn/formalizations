module

public import ConductorDescent.Interval.StrictSingle
public import ConductorDescent.Interval.StrictConclusion
import ConductorDescent.Interval.StrictOutside
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.Interval.StrictPossibilities

/-!
# The triple of sevens at order twenty

A lag of weight forty-two cannot contain just one prime
outside seven. The two triple partitions leave too few
ratio labels for two different outside primes.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
private theorem three (ko : Odd k) (n : Fintype.card G = 20)
    (h : SmallNorm.Three k 7 7 7 (rowBag (completedRow A))) :
    SplitsIntoCycles 3 7 (completedRow A) := by
  have pack : Packing k (rowBag (completedRow A)) [7, 7, 7] := by
    obtain ⟨d, a, ha, Y, ⟨_, _, b, hb, c, hc, rfl⟩, eq⟩ := h
    rw [eq, ← add_zero (cycleBag 7 c)]
    exact .cons (by decide) d ha (.cons (by decide) d hb (.cons (by decide) d hc .nil))
  exact pack.realize ko.pos.ne' (by decide) (by simp) (by rw [Fintype.card_option, n])

private theorem straight {X L} (ko : Odd k) (least : 7 = k.minFac) (pack : Packing k X L)
    (size : L.sum = 42) (cover : Cover 7 13 0 X) (mem : q ∈ L) : q = 7 := by
  by_contra ne
  obtain ⟨qp, qd, _⟩ := pack.part mem
  have nd : ¬ q ∣ 7 := mt (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp ne
  have := (cover.limit ko.pos.ne' pack mem).resolve_left nd
  have := (next least qp qd).resolve_left ne
  have := primes qp (by omega) (by omega)
  have rule (x) (hx : x ∈ L) : x = q ∨ x = 7 ∨ x = 7 := by
    by_cases d : x ∣ 7
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq (pack.part hx).1 (by decide)).mp d))
    exact .inl (cover.outside ko.pos.ne' least (dvd_refl _) (by decide) pack hx d mem nd)
  obtain ⟨i, j, a, sum, _, pos, _⟩ := totals rule
  have := pos mem
  rcases show q = 11 ∨ q = 13 by omega with rfl | rfl <;> omega

theorem twenty (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 20)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k 7 A) (s : Triple k 7 B) :
    Ready k A B := by
  obtain ⟨na, left⟩ := l.minus (by omega)
  obtain ⟨nb, right⟩ := s.minus (by omega)
  refine ⟨na, nb, 7, 3, l.prime, left.1, by decide, three ko n left, three ko n right,
    fun t ne => ?_⟩
  obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
  have d := dvd_refl 7
  have U := completed_cover (left.labels l.prime l.prime l.prime d d d)
  have V := completed_cover (right.labels l.prime l.prime l.prime d d d)
  have cover := U.corrected V ko.pos.ne' pair.1 pair.2.1 t
  exact pack.realize ko.pos.ne' l.prime (fun _ mem =>
    straight ko least pack (by omega) cover mem) (by
      rw [Fintype.card_sum, Fintype.card_option, n])

end ConductorDescent.Interval.Strict
