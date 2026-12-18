module

public import ConductorDescent.SmallNorm.SignedTen
import ConductorDescent.SmallNorm.ProjectedCompanions

/-!
# The surviving rows at order ten

A punctured eleven-cycle at the identity has sum minus one and
all its entries are eleventh roots.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Fintype G] {k : ℕ} {A B : G → ℂ}

private theorem letters (h : ElevenRow k (rowBag A)) : IsRow 11 A := by
  intro x
  have mem : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (Finset.mem_univ x)
  rw [h.2, puncture] at mem
  have eq := cycle_power (by decide : Nat.Prime 11) (Multiset.mem_of_mem_erase mem)
  exact eq.trans (one_pow _)

private theorem total (h : ElevenRow k (rowBag A)) : rowSum A = -1 := by
  change (rowBag A).sum = -1
  rw [h.2, puncture_sum (by decide : Nat.Prime 11)]

theorem eleven_normalized [Group G] (pair : (A, B) ∈ legendrePairs k G)
    (left : ElevenRow k (rowBag A)) (right : ElevenRow k (rowBag B)) :
    11 ∣ k ∧ (A, B) ∈ normalizedPairs 11 G :=
  ⟨left.1, ⟨letters left, letters right, pair.2.2⟩, total left, total right⟩

end ConductorDescent.SmallNorm.Time.Ten
