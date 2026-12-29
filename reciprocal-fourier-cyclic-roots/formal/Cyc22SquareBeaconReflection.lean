module

public import Cyc22SquareBeaconNodes

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Beacon

/-- Involution of the key field by negation. -/
@[expose] def negateKey : Key ≃ Key where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

/-- Backward character transform of a key function. -/
@[expose] noncomputable def reverseWave (q : ℂ) (s : Key → ℂ) (z : Key) :=
  ∑ t : Key, s t * W q (-z*t)

/-- Inverse transform obtained by dividing the backward wave by eleven. -/
@[expose] noncomputable def recover (q : ℂ) (s : Key → ℂ) (z : Key) :=
  reverseWave q s z / 11

theorem reflect_wave (q : ℂ) (s : Key → ℂ) (z : Key) :
    reverseWave q s z = packet q Finset.univ s (-z) := by
  unfold reverseWave packet
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (-z) t]

theorem crest_trace {q : ℂ} (hq : IsPrimitiveRoot q 22) (z : Key) :
    (∑ t : Key, W q (-z*t))=if z=0 then 11 else 0 := by
  simpa only [packet,Finset.sum_singleton,zero_mul,W_zero,one_mul,
    Finset.mem_singleton] using inverse_at hq {0} (fun _ => 1) z

end Panel.Beacon

end Singleton

end Regular

end Grading

end Cyc22.Rect
