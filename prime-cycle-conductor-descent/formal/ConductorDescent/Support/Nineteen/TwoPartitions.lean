module

public import ConductorDescent.Statements.NineteenEdges
public import ConductorDescent.Interval.NineteenConservation
import ConductorDescent.Interval.NineteenShort
import ConductorDescent.Support.Nineteen.LagPartitions
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Cycles.Lists

/-!
# Only two lag partitions remain for a pair of pentagon rows
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Layout Pair)

theorem layout_of_rows {k : ℕ} {A B : Row} (pair : Pair k A B) (a : J A) (b : J B) :
    Nonempty (Layout k A B) := by
  have L := a.packed pair
  have R := b.packed pair.swap
  obtain ⟨V⟩ := L.quartet pair.hk pair.row pair.size
  obtain ⟨W⟩ := R.quartet pair.hk pair.swap.row pair.size
  exact ⟨⟨pair,V,W⟩,L,R⟩

private theorem allowed : ∀ M ∈ fortyParts, (∀ p ∈ M, p = 5 ∨ p = 7) →
    M = [5,5,5,5,5,5,5,5] ∨ M = [5,7,7,7,7,7] := by decide +kernel

end Order19

/-- If both rows of a Legendre pair have type J, every prime splitting at a
nonzero lag has eight pentagons or one pentagon and five heptagons. -/
theorem two_lag_partitions_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5] ∨ (L.map Prod.fst).Perm [5,7,7,7,7,7] := by
  intro k ho least A B h a b t ht L split
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  obtain ⟨layout⟩ := layout_of_rows pair a b
  obtain ⟨M,hM,perm⟩ := (corrected_partitions_at_nineteen k ho least A B h).2 t ht L split
  rcases allowed M hM (fun p hp =>
    layout.short_primes split.packing p (perm.mem_iff.mpr hp)) with rfl | rfl
  · exact .inl perm
  exact .inr perm

theorem two_lag_partitions_at_nineteen_statement : TwoLagPartitionsAtNineteen :=
  two_lag_partitions_at_nineteen

end ConductorDescent.Statements
