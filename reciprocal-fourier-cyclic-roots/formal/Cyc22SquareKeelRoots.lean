module

public import Cyc22SquareKeelCorner00B
public import Cyc22SquareKeelCorner01B
public import Cyc22SquareKeelCorner02B
public import Cyc22SquareKeelCorner03B
public import Cyc22SquareKeelCorner04B
public import Cyc22SquareKeelCorner05B
public import Cyc22SquareKeelCorner06B
public import Cyc22SquareKeelCorner07B
public import Cyc22SquareKeelCorner08B
public import Cyc22SquareKeelCorner09B
public import Cyc22SquareKeelCorner10B
public import Cyc22SquareKeelCorner11B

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem all_crystal (r : Fin 12) (i : Fin 35) : secure (crystal r i) := by
  rcases reed_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact all_crystal_0 i
  · exact all_crystal_1 i
  · exact all_crystal_2 i
  · exact all_crystal_3 i
  · exact all_crystal_4 i
  · exact all_crystal_5 i
  · exact all_crystal_6 i
  · exact all_crystal_7 i
  · exact all_crystal_8 i
  · exact all_crystal_9 i
  · exact all_crystal_10 i
  · exact all_crystal_11 i

theorem all_plans {a : Plan} (v : a.ok) : secure a := by
  rcases path v with ⟨i,rfl⟩|⟨r,i,rfl⟩
  · exact all_quartz i
  · exact all_crystal r i

theorem identifiable {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : HalfFrame} {b : Bool} {g : Code} {a : Plan} {Z : FourSet}
    (d : usable a Z) (hp : printPair x b g a Z ∈ tier q 7 5) : filed a Z := by
  obtain ⟨f,g₀⟩ := high_screen hq d hp
  exact reclaim d.2 (all_plans d.1) f g₀

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
