module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.TimeSigns
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Seven

/-!
# Negative normalization at the small endpoint

The norm-two exclusion gives nonzero sums. After phasing
to signs, neither row can be positive.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]

theorem normalizes (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27) :
    Assembly.Normalizes k G := by
  intro P pair
  obtain ⟨a, ha, b, hb, valid, sa, sb⟩ := signed_pair ko pair
    (SmallNorm.seven ko least n.le pair) (SmallNorm.seven ko least n.le (swap_pair pair))
  exact ⟨a, ha, b, hb, valid, sa.resolve_right (minus ko least n valid sb),
    sb.resolve_right (minus ko least n (swap_pair valid) sa)⟩

end ConductorDescent.Interval.Time
