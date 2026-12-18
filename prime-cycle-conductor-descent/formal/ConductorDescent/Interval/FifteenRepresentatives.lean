module

public import ConductorDescent.Interval.FifteenCode
import ConductorDescent.Interval.FifteenBalance
import ConductorDescent.Interval.FifteenFillings
import ConductorDescent.Interval.FifteenFilter

/-!
# Lifts of the two representatives over the fifteenth roots

The two-lag test leaves the ternary point alone over the first
representative and the ternary point and the mixed table over the
second representative.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Ternary

variable {ξ : ℂ} {P : CyclicPair 8}

private theorem read_pair (h : IsPrimitiveRoot ξ 15)
    (hp : P ∈ normalizedPairs 15 (CyclicTime 8)) {W V : Word}
    (proj : projectAtEight 15 P = (row (ξ ^ 5) W, row (ξ ^ 5) V)) :
    ∃ U Z, P = (decode ξ W U, decode ξ V Z) := by
  obtain ⟨U, left⟩ := decode_above h hp.1.1 (congrArg Prod.fst proj)
  obtain ⟨Z, right⟩ := decode_above h hp.1.2.1 (congrArg Prod.snd proj)
  exact ⟨U, Z, Prod.ext left right⟩

/-- A lift of the first pair must equal the first pair. -/
theorem small_lift (h : IsPrimitiveRoot ξ 15)
    (hp : P ∈ normalizedPairs 15 (CyclicTime 8))
    (proj : projectAtEight 15 P = (row (ξ ^ 5) first, row (ξ ^ 5) second)) :
    P = (row (ξ ^ 5) first, row (ξ ^ 5) second) := by
  obtain ⟨U, Z, rfl⟩ := read_pair h hp proj
  have hu := filled_of_sum h (s := 0) (U := U) hp.2.1
  have hz := filled_of_sum h (s := 1) (U := Z) hp.2.2
  have eq := score_total false h (s := 0) (v := 1) (.inl ⟨rfl, rfl⟩)
    (U := U) (Z := Z) hp.1
  obtain ⟨rfl, rfl⟩ := first_lifts hu hz eq
  rw [decode_plain, decode_plain]

/-- Each nonternary lift of the second pair belongs to the displayed mixed orbit. -/
theorem large_lift (h : IsPrimitiveRoot ξ 15)
    (hp : P ∈ normalizedPairs 15 (CyclicTime 8))
    (proj : projectAtEight 15 P = (row (ξ ^ 5) repeated, row (ξ ^ 5) repeated)) :
    P = (row (ξ ^ 5) repeated, row (ξ ^ 5) repeated) ∨ P ∈ Mixed.orbit ξ := by
  obtain ⟨U, Z, rfl⟩ := read_pair h hp proj
  have hu := filled_of_sum h (s := 2) (U := U) hp.2.1
  have hz := filled_of_sum h (s := 2) (U := Z) hp.2.2
  have eq := score_total true h (s := 2) (v := 2) (.inr ⟨rfl, rfl⟩)
    (U := U) (Z := Z) hp.1
  rcases repeated_lifts hu hz eq with ⟨rfl, rfl⟩ | ⟨b, j, rfl, rfl⟩
  · exact .inl (Prod.ext (decode_plain _ _) (decode_plain _ _))
  · rw [decode_mixed h, decode_mixed h]
    have id (W : Mixed.Row) : Mixed.place (false, 0) W = W := by
      funext x
      exact congrArg W (mul_one x)
    right
    refine ⟨((b, j), (false, 0), (false, 0)), ?_⟩
    exact Prod.ext (id (Mixed.base ξ b j)) (id (Mixed.base ξ (!b) j))

end ConductorDescent.Interval.Fifteen
