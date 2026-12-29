module

public import BHFifthSharpStatement

import BHFifthTrace
import BHFifthDecoded
import BHP12BlockSolution
import BHP12MaximumSolution
import BHPrintedPairProfiles

/-! The upper bound for all remaining profiles uses the actual order-forty
threshold on the first image. The constant profile has zero limiting gap. -/

public section

namespace Butson.Fifth

open Quintic Filter DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial
open DirectionLaw.Optimizer.Monomial.FamilyRates
open scoped Topology

private theorem gap_rate (π : Profile) :
    Tendsto (printedGap π) atTop (𝓝 (rate π)) := by
  rw [BHPrintedPair.Transfer.Quintic.every_gap, BHP12Block.gap,
    BHP12Maximum.Readback.full_readback]
  exact full_absolute π

/-- The limiting gap of the order-25 fifth-root seed J exceeds that of every
   profile whose cyclic order differs from ten. -/
theorem remaining_density : RemainingDensity := by
  refine ⟨?_, by norm_num, fun π h => ⟨rate π, gap_rate π, (compare_rate π).1, ?_⟩⟩
  · rw [literal, ← attained_rate]
    exact gap_rate _
  rw [rate, (physical_sizes π).1, (physical_sizes π).2]
  rcases Arrangement.profiles π with ⟨_,_,_,e⟩ | ⟨_,_,e,_⟩ | ⟨_,_,_,e⟩
  · rw [(same_sizes e).1, (same_sizes e).2, fourier_zero, sub_self]
    norm_num
  · exact False.elim (h e)
  · exact le_trans (sub_le_self _ (by positivity))
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e))

end Butson.Fifth
