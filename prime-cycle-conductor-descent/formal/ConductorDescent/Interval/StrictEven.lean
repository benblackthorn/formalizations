module

public import ConductorDescent.Interval.StrictConclusion
public import ConductorDescent.Interval.StrictEvenRows
import ConductorDescent.Interval.StrictSingles
import ConductorDescent.Interval.StrictMixed
import ConductorDescent.Interval.StrictTwenty
import ConductorDescent.Interval.ShortRows

/-!
# Even descent through order twenty

A single cycle forces a single cycle on the other row.
Below twenty no triples fit, while at twenty they both
have uniform length seven. The same reduction leaves only
two triples at any larger even order in the strict interval.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem reduce (ko : Odd k) (least : 7 = k.minFac) (lo : 14 ≤ Fintype.card G)
    (hi : Fintype.card G ≤ 26) (even : Even (Fintype.card G))
    (pair : (A, B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Ready k A B ∨ (22 ≤ Fintype.card G ∧ ∃ q r, Triple k q A ∧ Triple k r B) := by
  rcases even_rows ko least hi even pair.1 sa with ⟨q, l⟩ | ⟨q, l⟩ <;>
    rcases even_rows ko least hi even pair.2.1 sb with ⟨r, s⟩ | ⟨r, s⟩
  · exact .inl (singles ko least lo hi pair l s)
  · exact (mixed ko least lo hi pair l s).elim
  · exact (mixed ko least lo hi (swap_pair pair) s l).elim
  by_cases big : 22 ≤ Fintype.card G
  · exact .inr ⟨big, q, r, l, s⟩
  have := l.length
  have := s.length
  have := l.choices
  have := s.choices
  obtain rfl : q = 7 := by omega
  obtain rfl : r = 7 := by omega
  exact .inl (twenty ko least (by omega) pair l s)

theorem early (ko : Odd k) (least : 7 = k.minFac) (lo : 14 ≤ Fintype.card G)
    (hi : Fintype.card G ≤ 20) (even : Even (Fintype.card G)) (ft : FeitThompson G)
    (some : (legendrePairs k G).Nonempty) : Assembly.Result k 7 G := by
  refine conclude ko least (by omega) ft ?_ some
  intro A B pair sa sb
  exact (reduce ko least lo (by omega) even pair sa sb).resolve_right fun h =>
    (show Fintype.card G < 22 by omega).not_ge h.1

end ConductorDescent.Interval.Strict
