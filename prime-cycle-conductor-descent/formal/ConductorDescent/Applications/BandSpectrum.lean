module

public import ConductorDescent.Applications.CrossingMoments
public import ConductorDescent.Applications.BandBase
public import ConductorDescent.Applications.MotionHat
public import ConductorDescent.Applications.BlockSpectrum
import ConductorDescent.Applications.TimeConjugation

/-!
# Detecting one occupied level by a primitive character

The level containing the added site has size four modulo five.
Its complement is covered by the binary indicator argument.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open BinaryOverlap

variable {U : Heights} {a : ℤ} {w : ℕ}
variable {K : Type*} [Field K] [CharP K 5] {ω : K}

/-- Physical sites attaining one height. -/
@[expose]
def sites (U : Heights) (a : ℤ) : Finset (ZMod 29) :=
  Finset.univ.filter fun i => U (Multiplicative.ofAdd i) = a

theorem proper (h : RowCounts U) {a b : ℤ} (ha : ∃ i, U i = a)
    (hb : ∃ i, U i = b) (hn : a ≠ b) : BlockSize (sites U a) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hi' : i.toAdd ∈ sites U a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hj' : j.toAdd ∉ sites U a :=
    fun hy => hn ((Finset.mem_filter.mp hy).2.symm.trans hj)
  have hl : (sites U a).card < 29 := by
    suffices (sites U a).card < (Finset.univ : Finset (ZMod 29)).card by
      rwa [Finset.card_univ, ZMod.card] at this
    exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hg => hj' (hg (Finset.mem_univ _))⟩
  refine ⟨Finset.card_pos.mpr ⟨_, hi'⟩, hl, ?_⟩
  by_cases hz : a = 0
  · right
    have he := h (fun x => if x = a then 0 else 1) (by simp [hz])
    rw [← Multiplicative.ofAdd.sum_comp] at he
    have ht : 5 ∣ (sites U a)ᶜ.card := by
      simp only [sites, Finset.card_filter, Finset.compl_filter]
      simpa only [Int.emod_zero, ite_not] using he
    rw [Finset.card_compl, ZMod.card] at ht
    omega
  left
  have he := h (fun x => if x = a then 1 else 0) (by simp [Ne.symm hz])
  rw [← Multiplicative.ofAdd.sum_comp] at he
  simpa only [sites, Int.emod_zero, Finset.card_filter] using he

theorem spectrum (hω : IsPrimitiveRoot ω 29) {j : ZMod 29} (hj : j ≠ 0)
    (h : RowCounts U) {a b : ℤ}
    (ha : ∃ i, U i = a) (hb : ∃ i, U i = b) (hn : a ≠ b) :
    hat ω j (level U a) ≠ 0 := by
  have he := (proper h ha hb hn).spectrum (Progression.char_primitive hω hj)
  have hj' (i : ZMod 29) : χ ω j ^ i.val = χ ω (j * i) := by
    rw [← char_smul hω, ZMod.natCast_zmod_val, mul_comm]
  rw [hat, ← Multiplicative.ofAdd.sum_comp]
  simpa only [level, toAdd_ofAdd, one_mul, hj', apply_ite, map_one, map_zero,
    ite_mul, zero_mul, sites, Finset.sum_filter] using he

end ConductorDescent.HeightFactors
