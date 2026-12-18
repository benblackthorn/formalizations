module

public import ConductorDescent.Interval.TriangleLists
public import ConductorDescent.Interval.LagProduct

/-!
# Products on triangles and pentagons
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary

theorem triangle_product (a : ℂ) : (cycleBag 3 a).prod = a ^ 3 :=
  phase_product 3 (by decide) a (by decide)

theorem pentagon_product (a : ℂ) : (cycleBag 5 a).prod = a ^ 5 :=
  phase_product 5 (by decide) a (by decide)

end ConductorDescent.Interval.Triangles
