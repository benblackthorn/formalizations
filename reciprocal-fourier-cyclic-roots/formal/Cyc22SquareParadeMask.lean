module

public import Cyc22SquareParadeRead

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

theorem on_mix {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {d : Key → ℂ}
    (test : panelTest q Xᶜ M N a b α β d) (t : Key) :
    packet q X (recover q (mix N (M∪N)ᶜ (shortWave q a b α β) d)) t =
      mix N (M∪N)ᶜ (shortWave q a b α β) d t := by
  refine on_frequencies hq ?_ t
  intro z hz
  rw [read_mix hq]
  exact test.2 z hz

theorem from_panel {q α β : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {d : Key → ℂ}
    (test : panelTest q Xᶜ M N a b α β d) :
    lines q X M N a b (recover q (mix N (M∪N)ᶜ (shortWave q a b α β) d)) α β := by
  constructor
  · intro t m
    rw [on_mix hq test,mix,ite_eq_right (by simp [m] : t∉(M∪N)ᶜ)]
    by_cases n : t∈N
    · rw [ite_eq_left n,test.1 _ (Finset.mem_inter.mpr ⟨m,n⟩)]
      ring
    · rw [ite_eq_right n]; ring
  · intro t n
    rw [on_mix hq test,mix,ite_eq_right (by simp [n] : t∉(M∪N)ᶜ),ite_eq_left n]
    ring

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
