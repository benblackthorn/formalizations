module

public import ConductorDescent.Interval.Small.SingleGap
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.Interval.ShortRows

/-!
# One prime cycle in each adjusted row
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

theorem single (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (even : Even (Fintype.card G)) (hi : Fintype.card G + 1 < 3 * p)
    (small : Fintype.card G < (p - 1) * (p + 1)) (row : IsRow k A)
    (sign : rowSum A = -1 ∨ rowSum A = 1) : ∃ q, Single k q A := by
  obtain ⟨X, adj, cy⟩ := adjusted_of_bound ko least pp (by omega) small row sign
  obtain ⟨j, size⟩ := even
  have := adj.size
  have odd : Odd X.card := ⟨X.card / 2, by omega⟩
  obtain ⟨qp, qd, a, ha, eq⟩ := one_of_odd ko least cy odd (by omega)
  exact ⟨X.card, qp, qd, a, ha, eq ▸ adj⟩

variable [Group G]

theorem early (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : 6 ≤ Fintype.card G) (even : Even (Fintype.card G))
    (hi : Fintype.card G + 1 < 3 * p) (small : Fintype.card G < (p - 1) * (p + 1))
    (nonzero : ∀ {A B : G → ℂ}, (A, B) ∈ legendrePairs k G → rowSum A ≠ 0)
    (split : ∀ {A B : G → ℂ}, (A, B) ∈ legendrePairs k G →
      ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t))) :
    (legendrePairs k G).Nonempty → Assembly.Result k p G := by
  have min : 3 ≤ k.minFac := by omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  refine descent ko least (by omega) nonzero ?_
  intro A B pair sa sb
  obtain ⟨q, a⟩ := single ko least pp even hi small pair.1 sa
  obtain ⟨r, b⟩ := single ko least pp even hi small pair.2.1 sb
  have l := a.length.resolve_right (no_short_single ko min n pair a b (split pair t ne))
  have c := swap_pair pair
  have u := b.length.resolve_right (no_short_single ko min n c b a (split c t ne))
  have odd : Odd (Fintype.card G + 1) := by
    obtain ⟨j, hj⟩ := even
    exact ⟨j, by omega⟩
  have left := (a.minus l).1
  have right := (b.minus u).1
  obtain ⟨hp, hd, ia⟩ := single_completion ko least (.inr ⟨odd, hi⟩) pair.1 left
  obtain ⟨_, _, ib⟩ := single_completion ko least (.inr ⟨odd, hi⟩) pair.2.1 right
  exact ⟨_, 1, hp, hd, by omega, ⟨ia, ib, pair.2.2⟩, left, right⟩

end ConductorDescent.Interval.Small
