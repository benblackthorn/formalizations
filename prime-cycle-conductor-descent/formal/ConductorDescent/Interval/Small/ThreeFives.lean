module

import ConductorDescent.Interval.Small.EdgeCases
public import ConductorDescent.Interval.Small.ChargeBounds
import ConductorDescent.Interval.ShapeApply

/-!
# Three pentagons per row force descent at order fourteen
-/

public section

namespace ConductorDescent.Interval.Small.Signs

open Boundary Finset Labels
open scoped Classical

universe u

variable {k j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ} {χ : G → ℤ} {z w : ℂ}

local notation "Idx" => Option (Fin 2)

variable (P : Marked k 5 (Fin 2) A) (Q : Marked k 5 (Fin 2) B)
variable [Group G]

private theorem descend (lo : 5 ≤ k.minFac) (n : Fintype.card G = 14)
    (h : Balanced χ) (l : IsRow k A) (r : IsRow k B)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t))
    (lock : Locked P.code Q.code) : IsRow 5 A := by
  apply P.over_prime
  by_contra! nz
  obtain ⟨x, nx, active, cut, miss⟩ := lock.pick_edge lo nz
  have s := pick_symmetric nx
  have db : Distinct Q := rigid s miss
  have nq : ∃ i, Q.code i ≠ 0 := ⟨0, fun e => miss (automatic s (.inl e))⟩
  obtain ⟨y, ny, _, _, second⟩ := lock.flip.pick_edge lo nq
  have da : Distinct P := rigid (pick_symmetric ny) second
  have left := no_single P Q h n l r da db cyc
  have right := no_single Q P h n r l db da (fun t ne => Shape.reverse_cycles (cyc t ne))
  have same : pick x (P.code 0) = pick x (P.code 1) ↔
      pick x (Q.code 0) = pick x (Q.code 1) :=
    ⟨twin lo s db right, twin lo s da left⟩
  have a : pick x (P.code 0) ≠ 0 ∨ pick x (P.code 1) ≠ 0 := by
    obtain ⟨i, hi⟩ := active
    fin_cases i
    · exact .inl hi
    exact .inr hi
  exact no_weights (total P h) (total Q h) (energy P Q h n l r da db cyc)
    (parity P h none) (parity P h (some 0)) (parity P h (some 1))
    (parity Q h none) (parity Q h (some 0)) (parity Q h (some 1))
    a cut miss (not_all lo nx Q.code) same (weight_dvd P Q lo n h l r cyc nx active)

/-- At order fourteen with `5 ≤ k.minFac`, if the completed rows and all
nonidentity corrected lags split into pentagons, both rows consist of fifth roots. -/
theorem three_fives (hk : k ≠ 0) (lo : 5 ≤ k.minFac) (n : Fintype.card G = 14)
    (l : IsRow k A) (r : IsRow k B)
    (a : SplitsIntoCycles 3 5 (completedRow A)) (b : SplitsIntoCycles 3 5 (completedRow B))
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 5 (correctedList A B t)) :
    IsRow 5 A ∧ IsRow 5 B := by
  obtain ⟨P⟩ := mark (j := 2) hk (by decide : 5 ≠ 0) l a
  obtain ⟨Q⟩ := mark (j := 2) hk (by decide : 5 ≠ 0) r b
  have lock : Locked P.code Q.code := by
    intro f u v act
    exact no_three_cut (by decide) n act
      (cross_dvd P Q f (by decide) (by decide) l r cyc u v)
  obtain ⟨χ, h⟩ := split n
  exact ⟨descend P Q lo n h l r cyc lock,
    descend Q P lo n h r l (fun t ne => Shape.reverse_cycles (cyc t ne)) lock.flip⟩

end ConductorDescent.Interval.Small.Signs
