module

public import PESharpShape

public section
noncomputable section

/-! # All integral loads for the binomial and Poisson laws -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Filter Topology
variable {R J m : ℕ} {z : Fin J → ℝ}

theorem both_laws : BothLaws := by
  intro J m hJ hm
  have hp : (0:ℝ) < m := by positivity
  refine ⟨exists_optimum hJ hp,limit_form hm,trim_limit hJ hm,psi_bound hJ hp,?_⟩
  intro R hr
  obtain ⟨z,hz,he⟩ := attain R J hp.le
  exact ⟨⟨z,hz.1,he.symm⟩,fun h _ hz he => levels h hm hr hz he,
    trim_finite hm hr,sandwich hJ hp hr⟩

end PolylogExtractors.Bin

end
