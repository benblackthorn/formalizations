module

public import Cyc22PaleyRootTest
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.SDiff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- z denotes the retained hole, l the normalized residue restored
to the negative word. Both coordinates use the same normalization. -/
abbrev NormalCompletion (P N : Keys) (z l : F) (c : Bool) : Prop :=
  z ≠ l ∧ l ∉ N ∧ P = unshift z (colour c) ∧ insert l N = unshift z (colour (!c))

theorem completion_five :
    NormalCompletion (interiorNine \ listedRoots 5) (listedRoots 5) 1 0 false := by
  decide

theorem completion_ten :
    NormalCompletion (interiorNine \ listedRoots 10) (listedRoots 10) 0 1 true := by
  decide

/-- The filled smaller word is exactly the opposite complete colour.
This does not yet supply the missing physical Fourier equation. -/
theorem normal_completion (q : C22ProjectiveRoot) {P N T : Keys} (b : SplitNine P N)
    (ht : T.card = 5) {a d : ℂ}
    (he : ∀ t ∈ T, signedWave q P N t = a + d * capWave q t) :
    NormalCompletion P N 1 0 false ∨ NormalCompletion P N 0 1 true := by
  have hp := forced_powers b (moments_of_interpolation q he) ht
  obtain ⟨hn,ha⟩ := normalized_negatives b hp
  have hu := normalized_positive b
  rcases ha with h|h
  · rw [h] at hn
    left
    rw [hu,hn]
    exact completion_five
  · rw [h] at hn
    right
    rw [hu,hn]
    exact completion_ten

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
