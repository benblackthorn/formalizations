module

public import Cyc22GapTwoSurveyGeometry
public import Cyc22Shared93PacketVocabulary

public section

open Cyc22.Shared93 renaming W_add → wave_add

open scoped BigOperators Classical

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit GapTwo

namespace Lag.Five

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- After shifting the low singleton to key 0, the minus
sign on the singleton is measured on N, not on a re-sorted first triple. -/
@[expose] def paint (N : Finset Key) (t : Key) : ℤ := if t ∈ N then -1 else 1

/-- Cancellation of the packet by a signed scalar on both frequency layers. -/
@[expose] def fixed (q : ℂ) (X M N : Finset Key) (u : Key → ℂ) (c : ℂ) : Prop :=
  ∀ t ∈ M ∪ N, packet q X u t + c*(paint N t:ℂ)=0

variable {q : ℂ} {X M N : Finset Key} {y : Key} {u v : Key → ℂ}

end Lag.Five

end Cyc22.Rect
