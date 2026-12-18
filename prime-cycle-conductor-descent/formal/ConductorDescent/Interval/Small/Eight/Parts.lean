module

public import ConductorDescent.Interval.Small.Eight.Cyclic
public import ConductorDescent.Interval.Small.Descent
import ConductorDescent.Interval.TriangleBounds
import ConductorDescent.Interval.TriangleTotals
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Interval.PrimeInventory

/-!
# The completed rows and corrected lists at nonidentity lags split into triangles
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem parts (ho : Odd k) (dv : 3 ∣ k) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G) : Assembly.Parts 3 3 (A,B) := by
  have row {L : G → ℂ} (ha : IsRow k L) (sum : rowSum L = -1) :
      SplitsIntoCycles 3 3 (completedRow L) := by
    apply split_balanced ho.pos.ne' (completed_zero ha sum).1
    · rw [Assembly.completed]
      exact Triangles.balanced_row ho dv size ha sum
    rw [Fintype.card_option,size]
  refine ⟨row pair.1.1 pair.2.1,row pair.1.2.1 pair.2.2,?_⟩
  intro t nt
  apply split_balanced ho.pos.ne' (corrected_row (P := (A,B)) pair.1.1 pair.1.2.1 t)
  · exact Triangles.balanced_eight ho dv size pair t nt
  rw [Fintype.card_sum,Fintype.card_option,size]

theorem local_eight (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G) : Assembly.Local k 3 (A,B) := by
  have dv : 3 ∣ k := least.symm ▸ Nat.minFac_dvd k
  refine ⟨3,3,by decide,dv,parts ho dv size pair,?_⟩
  have alt := (signed ho least size pair.1 (.inl pair.2.1) (.inl pair.2.2)).2.2
  rcases alt with cy | ⟨l,r⟩
  · obtain ⟨some,down⟩ := cyclic ho dv size pair cy
    refine ⟨some,fun away => ?_⟩
    have use := down (fun h => away (.inl h))
    exact ⟨⟨use.1,use.2,pair.1.2.2⟩,pair.2⟩
  have base : (A,B) ∈ legendrePairs 3 G := ⟨l,r,pair.1.2.2⟩
  exact ⟨⟨_,base⟩,fun _ => ⟨base,pair.2⟩⟩

end ConductorDescent.Interval.Small.EightSites
