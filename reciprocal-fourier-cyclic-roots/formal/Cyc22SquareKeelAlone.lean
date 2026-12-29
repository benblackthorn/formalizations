module

public import Cyc22SquareKeelRows

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem pair_zero {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {u : Key → ℂ}
    (x : X.card=7) (vsz : 7≤(M∪N).card)
    (law : lines q X M N a b u 0 0) : ∀ t,packet q X u t=0 := by
  have vanish : ∀ t∈M∪N,packet q X u t=0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with m|n
    · simpa [shortWave] using law.1 t m
    · simpa [shortWave] using law.2 t n
  have g : fixed q X M N u 0 := by
    intro t h
    rw [vanish t h]
    simp
  exact zero_fixed hq x vsz g

theorem no_ghost {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {a b : Key} {d : Key → ℂ}
    (x : X.card=7) (vsz : 7≤(M∪N).card)
    (test : panelTest q Xᶜ M N a b 0 0 d) : ∀ t∈(M∪N)ᶜ,d t=0 := by
  intro t h
  have n : t∉N := fun w => (Finset.mem_compl.mp h) (Finset.mem_union.mpr (.inr w))
  have k := pair_zero hq x vsz (from_panel hq test) t
  rw [on_mix hq test,mix,ite_eq_left h,ite_eq_right n] at k
  simpa [shortWave] using k

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
