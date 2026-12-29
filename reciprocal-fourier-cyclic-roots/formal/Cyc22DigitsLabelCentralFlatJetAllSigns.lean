module

public import Cyc22DigitsLabelCentralFlatJetSignNeither
public import Cyc22DigitsLabelCentralFlatJetSignThird
public import Cyc22DigitsLabelCentralFlatJetSignSecond
public import Cyc22DigitsLabelCentralFlatJetSignBoth

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem pass_three : signTree nineSites 3 ∅ = true :=
  fork (fork treeNeither3 treeThird3) (fork treeSecond3 treeBoth3)

theorem pass_four : signTree nineSites 4 ∅ = true :=
  fork (fork treeNeither4 treeThird4) (fork treeSecond4 treeBoth4)

variable {N : Keys} {y t : Labels}

theorem allowed_all (h₀ : 0 ∉ N) (h₁ : 1 ∉ N) (hl : 3 ≤ N.card)
    (hu : N.card ≤ 4) : ScalarAllowed N := by
  have hat : ∀ x ∈ N, x ∈ nineSites := fun _ hx =>
    nine_cover (fun e => h₀ (e ▸ hx)) (fun e => h₁ (e ▸ hx))
  have hn : N.card = 3 ∨ N.card = 4 := by omega
  rcases hn with h|h
  · simpa only [Finset.empty_union] using all_signed nineSites 3 ∅ N h hat pass_three
  simpa only [Finset.empty_union] using all_signed nineSites 4 ∅ N h hat pass_four

/-- The normalized signed word itself excludes every
non-puncture. No count, rank or support table is input. -/
theorem normalized_cut (q : C22ProjectiveRoot) (f : Trimmed y t)
    (h₀ : 0 ∉ N) (h₁ : 1 ∉ N) (hl : 3 ≤ N.card) (hu : N.card ≤ 4)
    (hz : signedBorder N y t 0 1 = 0) :
    N = cutSet 0 1 ∨ N = cutSet 1 0 :=
  frame_cut q f (allowed_all h₀ h₁ hl hu) hz

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
