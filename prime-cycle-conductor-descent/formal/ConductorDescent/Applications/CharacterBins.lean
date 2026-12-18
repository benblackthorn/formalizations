module

public import ConductorDescent.Applications.BlockBins
public import ConductorDescent.Applications.FiveValues
import ConductorDescent.Applications.EdgeCount
import ConductorDescent.Applications.NonzeroProduct
import ConductorDescent.Applications.SlotDivisibility

/-!
# Evaluation of the pooled block equations

For L divisible by five, fix a nonidentity ratio of Lth powers.
The sum of the products of indicator spectra over both rows
vanishes in characteristic five. Conjugation negates the time positions.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

variable {A B : CyclicTime 29 → ℂ} {L r : ℕ} {z : ℂ}

theorem block_multiplicity (A : CyclicTime 29 → ℂ) (L : ℕ) (z : ℂ) (t : ZMod 29) :
    ∑ p ∈ blockBin A L z, differenceCount
      (physicalBlock A L p.1) (physicalBlock A L p.2) (-t) =
      occurrences (fun x => (A x * star (A (x * Multiplicative.ofAdd t))) ^ L) z := by
  simp only [physicalBlock, labelBlock, Function.comp_apply,
    edge_count (fun x => A x ^ L) t, Finset.sum_card_fiberwise_eq_card_filter]
  simp only [occurrences, edge_iff]

variable {K : Type*} [Field K] {ω : K}

/-- Spectrum of a block of physical time sites. -/
@[expose]
def transform (ω : K) (S : Finset (ZMod 29)) : K := ∑ x ∈ S, χ ω x

theorem sum_transform (hω : IsPrimitiveRoot ω 29) (A : CyclicTime 29 → ℂ) (L : ℕ) :
    ∑ z ∈ rowLabels L A, transform ω (physicalBlock A L z) = 0 := by
  have hh (i : ZMod 29) (_ : i ∈ Finset.univ) : A (Multiplicative.ofAdd i) ^ L ∈ rowLabels L A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [show (∑ z ∈ rowLabels L A, transform ω (physicalBlock A L z)) =
      ∑ i, χ ω i from Finset.sum_fiberwise_of_maps_to hh (χ ω)]
  simpa only [mul_one, ite_eq_right (by decide : (1 : ZMod 29) ≠ 0)] using orthogonal hω 1

variable [CharP K 5]

theorem stable_transform (hω : IsPrimitiveRoot ω 29) (S : Finset (ZMod 29)) :
    Stable (transform ω S) := by
  simp only [Stable, transform, map_sum, bar_character hω, map_inv₀, inv_inv]

private theorem product (hω : IsPrimitiveRoot ω 29) (S T : Finset (ZMod 29)) :
    transform ω S * bar K (transform ω T) =
      ∑ d, (differenceCount S T d : K) * χ ω d := by
  rw [← difference_transform hω]
  simp only [transform, χ, map_sum, map_pow, bar_primitive hω]

/-- The contribution of one row to the binary indicator equation. -/
@[expose]
noncomputable def bin (A : CyclicTime 29 → ℂ) (L : ℕ) (z : ℂ) (ω : K) : K :=
  ∑ p ∈ blockBin A L z,
    transform ω (physicalBlock A L p.1) * bar K (transform ω (physicalBlock A L p.2))

theorem bin_sum (hp : SplitPair r A B) (hl : 5 ∣ L) (hz : z ≠ 1)
    (hω : IsPrimitiveRoot ω 29) : bin A L z ω + bin B L z ω = 0 := by
  simp only [bin, product hω]
  rw [Finset.sum_comm, Finset.sum_comm (s := blockBin B L z), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d _
  obtain ⟨t, rfl⟩ := neg_surjective d
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_sum,
    block_multiplicity, block_multiplicity, ← Nat.cast_add,
    (CharP.cast_eq_zero_iff K 5 _).mpr (physical_bins hp hl _ hz), zero_mul]

end ConductorDescent.Progression
