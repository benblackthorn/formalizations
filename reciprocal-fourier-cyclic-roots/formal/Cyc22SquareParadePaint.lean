module

public import Cyc22SquareParadeTrace

public section

open Cyc22.Shared93 renaming W_add → wave_add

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

namespace Panel.Parade

open Beacon

theorem slide_tail {q : ℂ} (hq : IsPrimitiveRoot q 22) (N : Finset Key)
    (a : Key) (c : ℂ) (z : Key) :
    (∑ t : Key,(restored N ∅ c (fun _ => 0) t*W q (a*t))*W q (-z*t))=
    c*tailEntry q N (z-a) := by
  have e := inverse_row hq N ∅ c (fun _ => 0) (z-a)
  rw [Finset.sum_empty,zero_add] at e
  refine Eq.trans ?_ e
  unfold reverseWave
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc,←wave_add hq,show a*t+ -z*t= -(z-a)*t by ring]

theorem mix_parts (q : ℂ) (N H : Finset Key) (a b : Key)
    (α β : ℂ) (d : Key → ℂ) (t : Key) :
    mix N H (shortWave q a b α β) d t =
      (if t∈H then d t else 0) +
      restored N ∅ α (fun _ => 0) t * W q (a*t)+
      restored N ∅ β (fun _ => 0) t * W q (b*t) := by
  by_cases n : t∈N <;> simp [mix,shortWave,restored,n] <;> ring

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
