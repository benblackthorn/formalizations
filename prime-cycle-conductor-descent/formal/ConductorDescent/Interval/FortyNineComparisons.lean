module

import ConductorDescent.Interval.FortyNineRules
public import ConductorDescent.Interval.FortyNineBound
import ConductorDescent.Interval.NineLone

/-!
# The relaxed comparison system always has a solution

Every nonzero magnitude appears at least twice. If the
system failed at two magnitudes it would contradict the
small determinant bound. With three magnitudes the prime
would be at least eleven, where the previous tests apply.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

open Shape

variable {k j : ℕ} {f : Place → Label k}

private theorem outside (lo : 7 ≤ k.minFac) (lift : ∀ i, ∃ t, (7 : ℕ) • t = f i)
    (bad : ¬ Loose f) {i h : Place} (a : f i ≠ 0) (b : f h ≠ 0) :
    ∃ l, f l ≠ 0 ∧ ¬ Same (f i) (f l) ∧ ¬ Same (f h) (f l) := by
  by_contra! cover
  have use : Cover ![f i, f h] f := by
    intro t
    by_cases nz : f t = 0
    · exact Or.inl nz
    by_cases u : Same (f i) (f t)
    · exact Or.inr ⟨0, u.symm⟩
    exact Or.inr ⟨1, (cover t nz u).symm⟩
  apply bad
  apply two use lo
  · intro t
    rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
    · exact a
    exact b
  intro t
  rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
  · exact lift i
  exact lift h

variable {G : Type u} [Group G] [Fintype G] {W V : G → ℂ}

theorem comparisons (A : Marked k 7 (Fin 3) W) (B : Marked k 7 (Fin 3) V)
    (least : 7 = k.minFac) (n : Fintype.card G = 27) (l : IsRow k W) (r : IsRow k V)
    (cyc : ∀ t : G, t ≠ 1 → SplitsIntoCycles j 7 (correctedList W V t))
    (active : ∃ i, pair A.code B.code i ≠ 0) : Loose (pair A.code B.code) := by
  by_contra bad
  have first := Nine.no_lone (A := A) (B := B) n l r cyc
  have second := Nine.no_lone (A := B) (B := A) n r l (fun t ne => reverse_cycles (cyc t ne))
  have many := Shape.repeated least.le first second
  have lift (i : Place) : ∃ t, (7 : ℕ) • t = pair A.code B.code i := by
    rcases i with i | i
    · exact Marked_preimage A i
    exact Marked_preimage B i
  obtain ⟨i, a⟩ := active
  obtain ⟨h, b, ab, _⟩ := outside least.le lift bad a a
  obtain ⟨m, c, ac, bc⟩ := outside least.le lift bad a b
  obtain ⟨paired, cover⟩ := six ab ac bc a b c (many i a) (many h b) (many m c)
  obtain ⟨q, qp, lo, hi, kill⟩ := three cover least.le (fun t => by
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
    · exact a
    · exact b
    exact c) (fun t => by
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
    · exact lift i
    · exact lift h
    exact lift m) bad
  have dv := Labels.divisible A B (by decide) l r cyc
  apply no_obstruction (k := k) (p := 7) qp lo hi
  exact arrange (a := A.code) (b := B.code)
    ⟨paired, lift, kill, rules n dv, rules n dv.swap, fun s => bad (relaxed s)⟩

end ConductorDescent.Interval.FortyNine
