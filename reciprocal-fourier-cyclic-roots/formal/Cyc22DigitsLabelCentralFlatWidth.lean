module

public import Cyc22DigitsLabelCentralFlatFits
public import Cyc22DigitsLabelCentralFlatDiagonal
public import Cyc22ActualBalancedProperCyclicFlatComplement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Sum

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

theorem sites_card (p : Masks) :
    (sites p).card = (p.2ᶜ).card + p.1.card := by
  rw [sites_apply,c22SelectedTaggedLabels_card]

/-- Balance uses the actual weights −1 for coordinates and +1 for
Fourier rows. The selected coordinates are the missing columns. -/
theorem sites_balanced (q : C22ProjectiveRoot) (p : Masks) :
    (∑ i ∈ sites p, (c22PhysicalProjectiveDecone q).weight i) = 0 ↔
      p.1.card = (p.2ᶜ).card := by
  rw [sites_apply,c22SelectedTaggedLabels_eq_disjSum,Finset.sum_disjSum]
  change (∑ _i ∈ p.2ᶜ, (-1 : ℂ)) + (∑ _j ∈ p.1, (1 : ℂ)) = 0 ↔ _
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_neg,
    mul_one,mul_one,add_comm,← sub_eq_add_neg,sub_eq_zero,Nat.cast_inj]

/-- Simultaneous complementation, without exchanging shores. -/
@[expose] def other (p : Masks) : Masks := (p.1ᶜ,p.2ᶜ)

theorem other_twice (p : Masks) : other (other p) = p := by
  simp only [other,compl_compl]

theorem sites_other (p : Masks) : sites (other p) = (sites p)ᶜ := by
  apply Finset.ext
  intro a
  rw [sites_apply,sites_apply,Finset.mem_compl]
  cases a <;> simp only [other,c22Inl_mem_selectedTaggedLabels,
    c22Inr_mem_selectedTaggedLabels,Finset.mem_compl]

theorem small_square {q : C22ProjectiveRoot} {p : Masks}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q)
    (h : C22ActualProperBalancedCyclicFlat q (sites p)) (hm : p.1.card ≤ 11) :
    p ∈ squareMasks 11 := by
  have hb := (sites_balanced q p).mp h.balanced
  have hf := h.flat
  rw [sites_apply] at hf
  have hfit : Fits p := by
    simpa only [compl_compl] using fits_of_flat (q := q) hb hm hf
  have hs := shore_size p.2
  have he := widths_of_fitting hc hd (p := p) (by omega) hm hfit h.nonempty h.noColoop
  exact mem_squareMasks.mpr ⟨mem_shape.mpr he,hfit⟩

theorem central_square {q : C22ProjectiveRoot} {p : Masks}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q)
    (h : C22ActualProperBalancedCyclicFlat q (sites p)) :
    p ∈ squareMasks 11 := by
  by_cases hm : p.1.card ≤ 11
  · exact small_square hc hd h hm
  have h' : C22ActualProperBalancedCyclicFlat q (sites (other p)) := by
    rw [sites_other]
    exact h.compl
  have hs := shore_size p.1
  have hm' : (other p).1.card ≤ 11 := by
    change (p.1ᶜ).card ≤ 11
    omega
  have ht := small_square hc hd h' hm'
  have hu := (mem_shape.mp (mem_squareMasks.mp ht).1).1
  change (p.1ᶜ).card = 11 at hu
  omega

/-- On the actual oriented middle square, a vanishing pair of
deletion counts recovers the entire original selected set. -/
theorem bin_zero {q : C22ProjectiveRoot} {p : Masks}
    (h : p ∈ squareMasks 11) :
    lineBin q p = (0,0) ↔ core q (sites p) = sites p := by
  obtain ⟨hu,hv⟩ := mem_shape.mp (mem_squareMasks.mp h).1
  let B := c22LabelResidualMaskEquiv (core q (sites p))
  have hB : sites B = core q (sites p) := sites_mask _
  change (11 - B.1.card,B.2.card - 11) = (0,0) ↔ _
  constructor
  · intro hb
    have hs : Below B p := sites_subset.mp (by rw [hB]; exact core_subset _ _)
    have h₁ := congrArg Prod.fst hb
    have h₂ := congrArg Prod.snd hb
    change 11 - B.1.card = 0 at h₁
    change B.2.card - 11 = 0 at h₂
    have he : B = p :=
      Prod.ext (Finset.eq_of_subset_of_card_le hs.1 (by omega))
        (Finset.eq_of_subset_of_card_le hs.2 (by omega)).symm
    exact hB.symm.trans (congrArg sites he)
  · intro he
    have heq := sites_injective (hB.trans he)
    simp only [heq,hu,hv,Nat.sub_self]

/-- One live support on the given selected labels. -/
abbrev Live (q : C22ProjectiveRoot) (p : Masks) : Prop :=
  p ∈ squareMasks 11 ∧ loss q (sites p) = 1 ∧ lineBin q p = (0,0)

/-- Both live supports on one ordered pair, not twice a marginal. -/
abbrev Joint (q : C22ProjectiveRoot) (p : Masks) : Prop :=
  Live q p ∧ Live q (other p)

theorem live_of_cyclic {q : C22ProjectiveRoot} {p : Masks}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q)
    (h : C22ActualProperBalancedCyclicFlat q (sites p)) :
    Live q p := by
  have ht := central_square hc hd h
  have hl := positive_of_cyclic h.nonempty h.noColoop
  have hle := hc p ht
  have he : loss q (sites p) = 1 := by omega
  exact ⟨ht,he,(bin_zero ht).mpr ((core_eq_iff he).mpr h.noColoop)⟩

theorem joint_of_cyclic {q : C22ProjectiveRoot} {p : Masks}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q)
    (h : C22ActualProperBalancedCyclicFlat q (sites p)) :
    Joint q p := by
  refine ⟨live_of_cyclic hc hd h,live_of_cyclic hc hd ?_⟩
  rw [sites_other]
  exact h.compl

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
