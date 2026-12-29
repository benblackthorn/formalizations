module

public import BHT4UnitaryCarrier
public import BHT4AngularReach
public import BHT4LiteralUnit

import Mathlib.Topology.Instances.Matrix

public section

/- In both statements the carrier is the actual G on the physical
   coordinates. All memberships and topological closure are supplied. -/
namespace BHT4Block.Physical

open BHP3Rect (literal)
open BHP3Rect.Integral (powers)
open BHT4Block.Velocity (IsVelocity)

theorem G_closed (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    IsClosed (carrier (G ζ hζ)) :=
  closed_image (Subgroup.closure (Set.range (gen ζ hζ)))

theorem C_closed (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    IsClosed (carrier (C ζ hζ)) :=
  closed_image (Subgroup.closure ({gen ζ hζ 1} : Set Full))

end BHT4Block.Physical
