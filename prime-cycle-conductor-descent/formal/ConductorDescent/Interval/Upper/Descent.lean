module

public import ConductorDescent.Interval.Upper.UniformTriples
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.Upper.ThirtyFour
import ConductorDescent.Interval.Upper.ThirtySix
import ConductorDescent.Interval.Upper.ThirtyEight

/-!
# Descent throughout the interval for least prime divisor at least eleven
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

variable [Group G]

/-- At order 34, 36 or 38 the first row has a triple of mixed lengths
and the second row also has a triple. -/
def LastThree (k : ℕ) (A B : G → ℂ) : Prop :=
  (Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38) ∧
    (∃ w : Triple k A, ¬ (w.q = w.r ∧ w.r = w.s)) ∧ Nonempty (Triple k B)

theorem reduce (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Agreed k A B ∨ p = 11 ∧ (LastThree k A B ∨ LastThree k B A) := by
  rcases Nat.even_or_odd (Fintype.card G + 1) with even | odd
  · exact .inl (even_signs b even A B pair sa sb)
  by_cases wide : 17 ≤ p ∨ Fintype.card G + 1 < 3 * p
  · exact .inl (wide_signs b odd wide A B pair sa sb)
  push Not at wide
  by_cases one : Dominant A ∨ Dominant B
  · exact .inl (common_if_large b pair odd wide.2 sa sb one)
  push Not at one
  obtain ⟨w⟩ := triples b pair.1 odd sa one.1
  obtain ⟨v⟩ := triples b pair.2.1 odd sb one.2
  have lt := strict_length b odd
  rcases w.resolve b pair lt wide.1 v with l | ⟨hp, n, mix⟩
  · rcases v.resolve b (swap_pair pair) lt wide.1 w with r | ⟨hp, n, mix⟩
    · exact .inl (same_signs b pair odd l r (fun _ => no_positive b pair odd))
    exact .inr ⟨hp, .inr ⟨n, ⟨v, mix⟩, ⟨w⟩⟩⟩
  exact .inr ⟨hp, .inl ⟨n, ⟨w, mix⟩, ⟨v⟩⟩⟩

theorem no_last (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (bad : LastThree k A B) : False := by
  obtain ⟨n, ⟨w, mixed⟩, ⟨v⟩⟩ := bad
  rcases n with n | n | n
  · exact no_thirty_four b pair n mixed v
  · exact no_thirty_six b pair n mixed v
  exact no_thirty_eight b pair n mixed v

theorem descent (b : Bounds k p G) (ft : FeitThompson G) :
    (legendrePairs k G).Nonempty → Result k p G := by
  refine conclusion b ft ?_
  intro A B pair sa sb
  rcases reduce b pair sa sb with ok | ⟨rfl, bad | bad⟩
  · exact ok
  · exact (no_last b pair bad).elim
  exact (no_last b (swap_pair pair) bad).elim

end ConductorDescent.Interval.Upper
