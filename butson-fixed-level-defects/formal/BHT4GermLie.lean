module

public import BHT4RealGerms

public section

/- Intrinsic commutator closure of the real germ subspace. The only
   closed set needed for the derivative step is the germ subspace itself. -/
namespace BHT4Block.Physical

open Filter
open scoped Topology

variable {H : Subgroup Full} {X Y : Space}

theorem adjoint_action {A : Space} (a : A ∈ carrier H) (h : Y ∈ germs H) :
    A*Y*A.conjTranspose ∈ germs H := by
  obtain ⟨y,b,m,d⟩ := mem_germs.mp h
  refine mem_germs.mpr ⟨fun s => A*y s*A.conjTranspose, ?_, ?_, d.conjugate A⟩
  · simp only [b,mul_one,unitary_eq a]
  · exact m.mono fun _ hs => mul_mem H _ (mul_mem H _ a _ hs) _ (adjoint_mem a)

theorem bracket_mem (xg : X ∈ germs H) (yg : Y ∈ germs H) :
    X*Y - Y*X ∈ germs H := by
  obtain ⟨x,b,m,d⟩ := mem_germs.mp xg
  apply germ_slope (f := fun t => x t * Y * (x t).conjTranspose)
  · exact m.mono fun _ ht => adjoint_action ht yg
  · exact d.bracket b m Y

end BHT4Block.Physical
