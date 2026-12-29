module

public import BHT4GermLie
public import BHT4TangentBracket

public section

/- Identification with any supplied embedded model at identity.
   No construction of such a chart is hidden in this equivalence. -/
namespace BHT4Block.Physical.Patch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Subgroup Full} (P : Patch (carrier H) V)

theorem push_mem (v : V) : P.push v ∈ germs H :=
  mem_germs.mpr ⟨P.ray v,P.ray_zero v,P.ray_inside v,P.ray_jet v⟩

end BHT4Block.Physical.Patch
