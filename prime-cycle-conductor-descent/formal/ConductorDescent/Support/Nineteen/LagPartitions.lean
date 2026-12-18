module

public import ConductorDescent.Statements.NineteenSplittings
import ConductorDescent.Support.Nineteen.PrimeLengths
import ConductorDescent.Support.Cycles.Reversal
import ConductorDescent.SmallNorm.Forty

/-!
# Prime partitions at opposite lags
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- Each nonidentity lag has a prime splitting. One can choose inverse splittings
at opposite lags. Every choice has a length partition from (24.1). -/
theorem corrected_partitions_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∃ R, InverseLags k A B R) ∧
    ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      ∃ M ∈ fortyParts, (L.map Prod.fst).Perm M := by
  intro k ho least A B h
  have size : Fintype.card Time = 19 := by simp [Time,CyclicTime]
  obtain ⟨R,id,hr,rev⟩ := paired_lists (by rw [size]; decide)
    (SmallNorm.five_lags ho least size.le h)
  refine ⟨⟨R,id,hr,fun t => ?_⟩,fun t _ L split => ?_⟩
  · rw [rev,List.map_map]
    simp only [Function.comp_def,conjugateCycle,conjugate_cycle,List.Perm.refl]
  apply (prime_parts_of_forty.2.2.2 _).mp
  constructor
  · intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    obtain ⟨p,d,_⟩ := split.1 c hc
    exact ⟨p,least.trans_le (Nat.minFac_le_of_dvd p.two_le d)⟩
  rw [split.packing.total,Interval.corrected_length,size]

theorem corrected_partitions_at_nineteen_statement : CorrectedPartitionsAtNineteen :=
  corrected_partitions_at_nineteen

end ConductorDescent.Statements
