module

public import ConductorDescent.Interval.LastAlphabet
import ConductorDescent.Interval.LastThin
import ConductorDescent.Interval.LastRegular
import ConductorDescent.Interval.LastPooled
import ConductorDescent.Interval.LastIndex
import ConductorDescent.Interval.ShortRows

/-!
# The two final even orders

For both signs the adjusted rows force the same projected
alphabet. At order twenty-four every lag has too many
agreements. At order twenty-six one ordinary ratio eliminates
a lag type and the large lags give an impossible subgroup.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {A B : G → ℂ} {k q r : ℕ}

theorem impossible (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k q A) (u : Triple k r B) : False := by
  have a := alphabet ko least n pair l u
  have b := alphabet ko least n (swap_pair pair) u l
  obtain ⟨d, i, j, left⟩ := profile ko.pos.ne' n l a
  obtain ⟨e, s, f, right⟩ := profile ko.pos.ne' n u b
  have lag (t) (ht : t ∈ off G) := batches ko least n pair l u a b (off_ne ht)
  rcases n with n | n
  · have x := left.half (m := 2) (.inl ⟨n, rfl⟩)
    have y := right.half (m := 2) (.inl ⟨n, rfl⟩)
    have low (t) (ht : t ∈ off G) : 22 ≤ hits A B t 1 := by
      rcases (lag t ht).1 n with regular | thin
      · rw [(regular.two x y (by decide)).1]
        decide
      exact thin.lower n x y
    have total := sum_le_sum low
    rw [sum_const, off_card, n, smul_eq_mul] at total
    have := totals24 left right n
    omega
  have x := left.half (m := 3) (.inr ⟨n, rfl⟩)
  have y := right.half (m := 3) (.inr ⟨n, rfl⟩)
  obtain ⟨low, high, z, hz, ne, total⟩ := totals26 left right n
  refine impossible_index a b n ?_ low high
  apply eliminate (h := fun t => hits A B t 1) (g := fun t => hits A B t z) n high total
  intro t ht
  rcases (lag t ht).2 n with full | three
  · obtain ⟨base, other⟩ := full.two x y (by decide)
    exact .inl ⟨base, other z hz ne⟩
  obtain ⟨base, other⟩ := three.three x y
  exact .inr ⟨base, other z hz ne⟩

end ConductorDescent.Interval.Last
