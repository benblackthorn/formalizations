module

public import ConductorDescent.Interval.Small.FiveRows
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictOutside
import ConductorDescent.Interval.StrictTotals
import ConductorDescent.Interval.TimeBands

/-!
# Thirteen labels suffice for the products at fourteen sites
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

theorem fourteen_row (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 14)
    (pair : (A, B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    rowSum A = -1 ∧ SplitsIntoCycles 3 5 (completedRow A) ∧ Cover 5 3 0 (rowBag A) := by
  rcases five_rows ko least (.inl n) pair.1 sa with ⟨q, s⟩ | ⟨q, r, X, adj, tri, l, u, _, sz⟩
  · have := s.length.resolve_right (no_positive_single ko least (.inl n) pair sb s)
    obtain rfl : q = 15 := by omega
    exact absurd s.prime (by decide)
  have := adj.size
  obtain rfl : q = 5 := by omega
  obtain rfl : r = 5 := by omega
  obtain ⟨neg, rfl⟩ := adj.minus (by omega)
  have p : Nat.Prime 5 := by decide
  refine ⟨neg, ?_, completed_cover (tri.labels p p p (dvd_refl _) (dvd_refl _) (dvd_refl _))⟩
  obtain ⟨da, a, ha, Y, ⟨db, dc, b, hb, c, hc, eq⟩, row⟩ := tri
  have pack : Packing k (rowBag (completedRow A)) [5, 5, 5] := by
    rw [row, eq, ← add_zero (cycleBag 5 c)]
    exact .cons p da ha (.cons p db hb (.cons p dc hc .nil))
  exact pack.realize ko.pos.ne' p (by simp) (by rw [Fintype.card_option]; omega)

private theorem five_only (ko : Odd k) (least : 5 = k.minFac) (cover : Cover 5 13 0 X)
    (pack : Packing k X L) (size : X.card = 30) : ∀ q ∈ L, q = 5 := by
  have choices (q) (hq : q ∈ L) (ne : q ≠ 5) : q = 7 ∨ q = 11 ∨ q = 13 := by
    obtain ⟨qp, qd, _⟩ := pack.part hq
    have miss : ¬ q ∣ 5 := fun e => ne ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp e)
    have lim := (cover.limit ko.pos.ne' pack hq).resolve_left miss
    have lo := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
    exact (small_primes qp lo (by omega)).resolve_left ne
  have all : ∀ z ∈ X, z ^ 5 ∈ powerImage 5 X := fun z hz =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)
  intro q hq
  by_contra neq
  have opts := choices q hq neq
  have rule (r) (hr : r ∈ L) : r = q ∨ r = 5 ∨ r = 5 := by
    by_contra! diff
    have := choices r hr diff.2.1
    have miss (x) (h : x ∈ L) (ne : x ≠ 5) : ¬ x ∣ 5 :=
      fun d => ne ((Nat.prime_dvd_prime_iff_eq (pack.part h).1 (by decide)).mp d)
    obtain ⟨_, a⟩ := pack.band ko.pos.ne' hq (miss q hq neq) all
    obtain ⟨_, b⟩ := pack.band ko.pos.ne' hr (miss r hr diff.2.1) all
    have := b.room a (pack.part hr).1 (pack.part hq).1 diff.1
    have := cover.image
    omega
  obtain ⟨i, j, s, sum, _, pos, _⟩ := totals rule
  have := pack.total
  have := pos hq
  rcases opts with rfl | rfl | rfl <;> omega

theorem fourteen_lags (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 14)
    (pair : (A, B) ∈ legendrePairs k G)
    (l : Cover 5 3 0 (rowBag A)) (r : Cover 5 3 0 (rowBag B)) (t : G) (ne : t ≠ 1) :
    SplitsIntoCycles 6 5 (correctedList A B t) := by
  have cover : Cover 5 13 0 (rowBag (correctedList A B t)) :=
    l.corrected r ko.pos.ne' pair.1 pair.2.1 t
  obtain ⟨L, pack⟩ := lengths (five_lags ko least (by omega) pair t ne)
  exact pack.realize ko.pos.ne' (by decide) (five_only ko least cover pack
    (by rw [corrected_length]; omega)) (by rw [Fintype.card_sum, Fintype.card_option]; omega)

end ConductorDescent.Interval.Small
