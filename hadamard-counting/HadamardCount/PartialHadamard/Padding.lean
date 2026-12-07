/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.PadCore
import HadamardCount.GramMatrix.HadamardMatrix

/-!
# `H(t, n)` is at most a number of square sign realizations

For `1 ≤ t ≤ n`, padding by copies of the first row maps `𝓗(t, n)` injectively into the
set of `n × n` sign realizations of `paddedGram`. Thus `H(t, n)` is at most their number.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

theorem padByFirstRow_signRealizations {t n : ℕ} (ht : 0 < t) {A : Matrix (Fin t) (Fin n) ℤ}
    (hA : IsPartialHadamard t n A) :
    padByFirstRow ht A ∈ signRealizations n n (paddedGram t n ht) :=
  ⟨padByFirstRow_gram ht hA, padByFirstRow_isSign ht hA⟩

theorem partialHadamardCount_le_paddedGram {t n : ℕ} (ht : 0 < t) (htn : t ≤ n) :
    partialHadamardCount t n ≤ (signRealizations n n (paddedGram t n ht)).ncard := by
  let e : Matrix (Fin t) (Fin n) ℤ ↪ Matrix (Fin n) (Fin n) ℤ :=
    ⟨padByFirstRow ht, padByFirstRow_injective ht htn⟩
  have himage : (((partialHadamardMatrices t n).map e : Finset _) : Set _) ⊆
      signRealizations n n (paddedGram t n ht) := by
    intro _ hM
    rcases Finset.mem_map.mp hM with ⟨A, hA, rfl⟩
    exact padByFirstRow_signRealizations ht (mem_partialHadamardMatrices.mp hA)
  calc
    partialHadamardCount t n = ((partialHadamardMatrices t n).map e).card :=
      (Finset.card_map e).symm
    _ ≤ (signRealizations n n (paddedGram t n ht)).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard himage (signRealizations_finite n n _)

end HadamardCount.PartialHadamard
