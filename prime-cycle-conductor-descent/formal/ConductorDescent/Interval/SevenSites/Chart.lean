module

public import ConductorDescent.Interval.SevenSites.Labels
import Mathlib.Tactic.Eval

/-!
# Making the label table

At positions 1, 2 and 4 the sign is positive. The first equality
tests the row sum with the extra positive site fixed at height zero.
The table is only a proposal. The next file checks every label it
uses against the definitions of the score and the mark.
-/

public section

namespace ConductorDescent.Interval.SevenSites

/-- Proposed six-bit labels indexed by absolute scores of admissible seven-site rows. -/
@[expose]
noncomputable def chart : ℕ := eval% (Id.run do
  let sign (i : ℕ) : ℤ := if i = 1 ∨ i = 2 ∨ i = 4 then 1 else -1
  let sites := List.range 7
  let mut acc := 0
  for n in [:78125] do
    let h (i : ℕ) := n / 5 ^ i % 5
    if 1 + (sites.map fun i => sign i * 8 ^ h i).sum = 0 then
      let lag (t : ℕ) : ℤ := 1 + (sites.map fun i =>
        let j := (i + t) % 7
        sign i * sign j * 16 ^ ((h i + 5 - h j) % 5)).sum
      let x := lag 1 + 2 ^ 20 * lag 2 + 2 ^ 40 * lag 3
      let digits := (sites.map h).filter (· != 0)
      let r := digits.headD 0
      let code := if digits.all (· == r) then digits.length + 8 * (r*r % 5)
                  else if x < 0 then 40 else 41
      acc := acc ||| (code <<< (6 * (x.natAbs % 73939)))
  return acc)

end ConductorDescent.Interval.SevenSites
