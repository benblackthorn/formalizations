module

public import ConductorDescent.Interval.SignedMixedEnd
public import ConductorDescent.Interval.Small.PuncturedEven
import ConductorDescent.Interval.Small.FiveRows
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.Eighteen

/-!
# Passing from signed triples to conductor descent

A single adjusted cycle already forces the companion by the
punctured-cycle theorem. At eighteen the remaining signed triples
are all mixed.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Strict ConductorDescent.Interval.Small
open scoped Classical

universe u

variable {k q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}

private theorem single_end (pair : (A,B) ∈ legendrePairs k G) (a : Single k q A)
    (b : Single k q B) (n : q = Fintype.card G + 1) : Reached k A B := by
  exact ⟨q,1,a.prime,a.divides,by omega,
    ⟨SingleShift.single_letters a n,SingleShift.single_letters b n,pair.2.2⟩,
    (a.minus n).1,(b.minus n).1⟩

theorem finish (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16 ∨ Fintype.card G = 18)
    (nonzero : ∀ {A B : G → ℂ}, (A, B) ∈ legendrePairs k G → rowSum A ≠ 0)
    (P : (G → ℂ) → Prop)
    (shape : ∀ {A : G → ℂ} {X : Multiset ℂ} {q r : ℕ}, Adjusted A X → Three k 5 q r X →
      (q = 5 ∨ q = 7) → (r = 5 ∨ r = 7) → q ≤ r → 5 + q + r = X.card → P A)
    (exclude : ∀ {A B : G → ℂ}, IsRow k A → IsRow k B → P A → P B → Tiled k A B → False) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  refine Small.descent ko least (by omega) nonzero ?_
  intro A B pair sa sb
  rcases five_rows ko least (.inr n) pair.1 sa with ⟨q,a⟩ | ⟨_,_,_,adj,tri,l,u,o,len⟩
  · obtain ⟨eq,b⟩ := SingleShift.companion ko least n pair sa sb a
    exact single_end pair a b eq
  have first := shape adj tri l u o len
  rcases five_rows ko least (.inr n) pair.2.1 sb with ⟨q,b⟩ | ⟨_,_,_,adj,tri,l,u,o,len⟩
  · obtain ⟨eq,a⟩ := SingleShift.companion ko least n (swap_pair pair) sb sa b
    exact single_end pair a b eq
  exact (exclude pair.1 pair.2.1 first (shape adj tri l u o len)
    (five_lags ko least (by omega) pair)).elim

/-- Conductor descent for every group of order eighteen at least prime five. -/
theorem at_eighteen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 18) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G :=
  finish ko least (.inr n) (five_at_18 ko least n) (Eighteen k)
    (eighteen n) (mixed_eighteen ko.pos least n)

end ConductorDescent.Interval.SignedEven
