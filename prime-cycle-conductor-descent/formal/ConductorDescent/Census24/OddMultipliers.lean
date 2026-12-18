module

public import ConductorDescent.Applications.PrimeAlphabets
public import ConductorDescent.Applications.PentagonWords
import ConductorDescent.Applications.SignsExclusion
import ConductorDescent.Applications.SecondPower
import ConductorDescent.Census24.Conclusion
import ConductorDescent.Census24.OddEndThree
import ConductorDescent.Census24.OddEndSeven
import ConductorDescent.Census24.OddEndEleven
import ConductorDescent.Census24.OddEndThirteen
import ConductorDescent.Census24.OddEndSeventeen
import ConductorDescent.Census24.OddEndNineteen
import ConductorDescent.Census24.OddEndTwentyThree
import ConductorDescent.Census24.OddEndTwentyNine
import ConductorDescent.Census24.OddThirtyOne
import ConductorDescent.Census24.OddEndThirtySeven
import ConductorDescent.Census24.OddFortyOne
import ConductorDescent.Census24.OddFortyThree
import ConductorDescent.Census24.OddFortySeven
import ConductorDescent.Census24.OddFiftyThree

/-!
# Only the multiplier five remains

The signed comparison supplies a common hypothesis for all
odd multipliers other than five. The base census supplies the
projected half-turn and the seven exceptional profiles.
-/

public section

namespace ConductorDescent.Census24

open Pentagon OddLabels

theorem signed_criterion : Criterion 2 :=
  projected_criterion five_bound (by decide) Pentagon.Signs.exclusion

private theorem primes : ∀ i : Fin 54, i.val.Prime →
    i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨
    i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨
    i.val = 41 ∨ i.val = 43 ∨ i.val = 47 ∨ i.val = 53 := by decide +kernel

theorem bounded_of_square (h₅ : PureAt 5) : BoundedPentagons (CyclicTime 24) 5 := by
  refine bounded_of_primes ?_
  intro q hq ht
  have h := primes ⟨q,Nat.lt_succ_of_le ht⟩ hq
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact signed_criterion.pureAt
  · exact pure3 five_bound signed_criterion
  · exact h₅
  · exact pure7 five_bound signed_criterion
  · exact pure11 five_bound signed_criterion
  · exact pure13 five_bound signed_criterion
  · exact pure17 five_bound signed_criterion
  · exact pure19 five_bound signed_criterion
  · exact pure23 five_bound signed_criterion
  · exact pure29 five_bound signed_criterion
  · exact pure31 signed_criterion
  · exact pure37 five_bound signed_criterion
  · exact pure41 signed_criterion
  · exact pure43 signed_criterion
  · exact pure47 signed_criterion
  · exact pure53 signed_criterion

end ConductorDescent.Census24
