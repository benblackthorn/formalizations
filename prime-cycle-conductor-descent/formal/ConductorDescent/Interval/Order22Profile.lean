module

public import ConductorDescent.Interval.StrictSingle
import ConductorDescent.Interval.Order22Counts
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.SmallNorm.Agreements

/-!
# The eleven labels at order twenty-two

Three projected thirteen-cycles at every lag would leave
at most ten terms of seventh power one. The full blocks
already give more agreements than this permits.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G]
    {A B : G → ℂ} {D T : Finset ℂ}

omit [Group G] in
private theorem total (n : Fintype.card G = 22) (h : Triple k 7 A) :
    147 ≤ SmallNorm.agreements 7 (rowBag A) := by
  obtain ⟨X, ⟨_, a, _, Y, ⟨_, _, b, _, c, _, y⟩, x⟩, eq⟩ := h.plus (by omega)
  have l := SmallNorm.agreements_add 7 (cycleBag 7 b) (cycleBag 7 c)
  have s := SmallNorm.agreements_add 7 (cycleBag 7 a) Y
  have all := SmallNorm.agreements_add 7 {1} X
  rw [SmallNorm.agreements_cycle (by decide : Nat.Prime 7),
    SmallNorm.agreements_cycle (by decide : Nat.Prime 7), ← y] at l
  rw [SmallNorm.agreements_cycle (by decide : Nat.Prime 7), ← x] at s
  rw [eq]
  omega

private theorem eleven (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 22)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k 7 A) (r : Triple k 7 B)
    (fixed : Near D q T) (few : D.card ≤ 13)
    (cover : ∀ t, (rowBag (correctedList A B t)).card ≤
      mass 7 D (rowBag (correctedList A B t)) + 4) : q = 11 := by
  by_contra diff
  have bound (t : G) (ne : t ≠ 1) : powerCount 7 1 (rowBag (correctedList A B t)) ≤ 10 := by
    obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
    obtain ⟨i, j, a, sum, cap, eq⟩ := counts ko.pos.ne' least pack (cover t) few fixed 1
    have := options (i := i) (j := j) fixed few (by omega)
    split at eq <;> omega
  have := SmallNorm.agreements_limit (A := A) (B := B) ko.pos pair.1 pair.2.1 _ bound
  have := total n l
  have := total n r
  omega

theorem profile (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 22)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k 7 A) (r : Triple k 7 B) :
    ∃ T : Finset ℂ, T.card = 11 ∧ ∀ z ∈ T, ∀ t : G, t ≠ 1 →
      powerCount 7 z (rowBag (correctedList A B t)) % 7 = 1 := by
  have d := dvd_refl 7
  obtain ⟨D, few, all⟩ := Cover.fixed (l.cover d d) (r.cover d d) ko.pos.ne' pair.1 pair.2.1
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
  obtain ⟨q, T, fixed⟩ := start ko.pos.ne' least pack (by omega) (all t)
  obtain rfl := eleven ko least n pair l r fixed few all
  refine ⟨T, fixed.band.2.1, ?_⟩
  intro z hz u hu
  obtain ⟨M, h, len⟩ := lag_packing ko least (by omega) pair hu
  obtain ⟨i, j, a, sum, _, eq⟩ := counts ko.pos.ne' least h (all u) few fixed z
  rw [ite_eq_left hz] at eq
  have := options (i := i) (j := j) fixed few (by omega)
  omega

end ConductorDescent.Interval.Order22
