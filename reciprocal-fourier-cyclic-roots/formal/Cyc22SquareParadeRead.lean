module

public import Cyc22SquareParadePaint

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

namespace Panel.Parade

open Beacon

/-- The two columns are independently shifted. Their point masses
−11·[z=a] and −11·[z=b] remain in tailEntry, even on a low hole. -/
theorem read_mix {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (N H : Finset Key) (a b : Key) (α β : ℂ) (d : Key → ℂ) (z : Key) :
    reverseWave q (mix N H (shortWave q a b α β) d) z =
      (∑ t∈H,d t*W q (-z*t))+α*tailEntry q N (z-a)+β*tailEntry q N (z-b) := by
  unfold reverseWave
  simp only [mix_parts,add_mul,Finset.sum_add_distrib]
  rw [prune,slide_tail hq,slide_tail hq]

theorem get_panel {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {u : Key → ℂ}
    (law : lines q X M N a b u α β) :
    panelTest q Xᶜ M N a b α β (fun t => packet q X u t+shortWave q a b α β t) := by
  refine ⟨inter_zero law,?_⟩
  intro z hz
  rw [←read_mix hq,←mix_formula law]
  exact inverse_missing hq (Finset.mem_compl.mp hz) u

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
