module

import ConductorDescent.Interval.Small.ThirteenShift
public import ConductorDescent.Interval.Small.SingleRows
import ConductorDescent.Interval.AssemblyTwo
import ConductorDescent.SmallNorm.Twelve
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.ShortRows

/-!
# Descent through the two-cycle boundary at thirteen
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable [Group G]

private theorem row (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 13) (pair : (A, B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Double k 7 7 A := by
  obtain ⟨q, r, a, l, h⟩ := short_row ko least (.inr n) pair.1 sa
  obtain ⟨i, j, b, x, y⟩ := short_row ko least (.inr n) pair.2.1 sb
  have := a.sorted
  have := a.total
  obtain rfl : r = 7 := by omega
  rcases l with rfl | rfl
  · exact (no_positive_thirteen ko least n pair a (cover35 b x y)).elim
  exact a

theorem thirteen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 13)
    (ft : FeitThompson G) : (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  refine descent ko least (by omega) (five_through_14 ko least (by omega)) ?_
  intro A B pair sa sb
  have a := row ko least n pair sa sb
  have b := row ko least n (swap_pair pair) sb sa
  obtain ⟨neg, l⟩ := a.minus (by omega)
  obtain ⟨neg', r⟩ := b.minus (by omega)
  have lags := seven_only ko least n pair (a.cover (by decide) (by decide))
    (b.cover (by decide) (by decide))
  refine ⟨7, 2, a.left, l.1, by omega, Assembly.two_descent ko a.left l.1
    (by omega) ft ⟨pair, neg, neg'⟩ (split_two ko.pos.ne' a.left (by omega) l)
    (split_two ko.pos.ne' b.left (by omega) r) ?_⟩
  intro t ne
  exact realize ko.pos.ne' a.left (lags t ne) (by
    rw [Fintype.card_sum, Fintype.card_option]; omega)

theorem ten_or_twelve (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 10 ∨ Fintype.card G = 12) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G :=
  early ko least (by decide) (by omega) ⟨Fintype.card G / 2, by omega⟩ (by omega) (by omega)
    (five_through_14 ko least (by omega)) (five_lags ko least (by omega))

end ConductorDescent.Interval.Small
