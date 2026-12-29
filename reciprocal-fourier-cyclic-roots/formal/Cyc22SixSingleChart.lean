module

public import Cyc22SixSingleColumns

/-! Realize all nine offsets in the child and recover the actual parity of each. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {V : Shore} {β : Fin 2} {z l : F}

private theorem offset_in (h : OffsetKeys V β z l) (hl : l ≠ 0)
    (w : F) (hw : w ≠ 0) (hw' : w ≠ l) :
    ∃ j ∈ V, c22ActualSiteResidue j - z = w := by
  have he : ∃ s : Fin 2, z+w ∈ keys V s := by
    by_cases hp : w^5 = l^5
    · exact ⟨opposite β, (h.2 w).mpr ⟨hp,hw'⟩⟩
    exact ⟨β, (h.1 w).mpr (opposite_fifth hw hl hp)⟩
  obtain ⟨s,hs⟩ := he
  exact ⟨c22ActualSiteAtCRT s (z+w), mem_keys.mp hs,
    by rw [c22ActualSiteAtCRT_residue, add_sub_cancel_left]⟩

private theorem offset_parity {D : Finset F} (hd : PowerMask D l) (hl : l ≠ 0)
    (h : OffsetKeys V β z l) (w : F) (s : Fin 2) (hs : z+w ∈ keys V s) :
    w ≠ 0 ∧ w ≠ l ∧ digit D w = colourBit β s := by
  have hn : l^5 ≠ 0 := pow_ne_zero 5 hl
  have hor : s = β ∨ s = opposite β := by
    fin_cases s <;> fin_cases β <;> decide
  rcases hor with rfl | hh
  · have he := (h.1 w).mp hs
    have hne : w^5 ≠ l^5 := fun hw => fifth_ne hl (hw.symm.trans he)
    have hz : w ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 5 ≠ 0)] at he
      exact (neg_ne_zero.mpr hn) he.symm
    have hm : w ∉ D := fun hm => hne ((hd w).mp hm).1
    exact ⟨hz, fun hw => hne (by rw [hw]), by simp [digit, hm, colourBit]⟩
  rw [hh] at hs ⊢
  obtain ⟨he, hne⟩ := (h.2 w).mp hs
  have hz : w ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 5 ≠ 0)] at he
    exact hn he.symm
  have hm := (hd w).mpr ⟨he,hne⟩
  exact ⟨hz, hne, by simp [digit, hm, colourBit, opposite_ne]⟩

theorem original_columns (h : OffsetKeys V β z l) (hl : l ≠ 0) :
    ∃ D, ColumnsAt V D β z l ∧ PowerMask D l := by
  let D := Finset.univ.filter (fun w : F => w^5 = l^5 ∧ w ≠ l)
  have hd : PowerMask D l := fun w => by simp [D]
  have h₀ : 0 ∉ D := by
    intro hm
    have he := ((hd 0).mp hm).1
    rw [zero_pow (by decide : 5 ≠ 0)] at he
    exact (pow_ne_zero 5 hl) he.symm
  have h₁ : l ∉ D := fun hm => ((hd l).mp hm).2 rfl
  refine ⟨D, ⟨hl, power_card hl hd, h₀, h₁, offset_in h hl, ?_⟩, hd⟩
  intro j hj
  apply offset_parity hd hl h
  rw [show z+(c22ActualSiteResidue j-z) = c22ActualSiteResidue j by ring, mem_keys, site_key]
  exact hj

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
