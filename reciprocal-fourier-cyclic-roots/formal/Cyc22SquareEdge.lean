module

public import Cyc22SquarePressure
public import Cyc22SquareTransfer
import Cyc22PhysicalZeroExtendRows
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Genuine slack, including on the two equalities that a
nonnegative slack test alone cannot settle. -/
abbrev Interior (p : Masks) : Prop :=
  majority p.1 + doubles p.2 < p.1.card ∧ doubles p.1 + majority p.2 < p.1.card

private theorem pressure_keys {p : Masks} (hf : Fits p) (he : ¬ Interior p) :
    max (keys p.1 0).card (keys p.1 1).card ≤ (keys p.2 0 ∪ keys p.2 1).card ∧
    (keys p.1 0 ∩ keys p.1 1).card ≤ min (keys p.2 0).card (keys p.2 1).card ∧
    (min (keys p.1 0).card (keys p.1 1).card ≤ (keys p.2 0 ∩ keys p.2 1).card ∨
      (keys p.1 0 ∪ keys p.1 1).card ≤ max (keys p.2 0).card (keys p.2 1).card) := by
  have h₁ := key_sizes p.1
  have h₂ := key_sizes p.2
  have h₃ := key_total p.1
  have h₄ := key_total p.2
  unfold Fits at hf
  unfold Interior at he
  rw [← key_majority,← key_majority] at hf
  rw [← key_majority,← key_majority] at he
  rw [key_inter,key_inter]
  omega

theorem interior_or_zero {q : C22ProjectiveRoot} {p : Masks}
    (hf : Fits p) (he : ¬ Interior p) (w : Fin 22 → ℂ)
    (hs : ∀ i, w i ≠ 0 → i ∈ p.1)
    (hz : ∀ i ∈ p.2, c22ActualPositiveTransform q w i = 0) :
    w = 0 := by
  let A := c22ActualCRTParityWord w 0
  let B := c22ActualCRTParityWord w 1
  have hx : Within (keys p.1 0) A := fun _ hi => mem_keys.mpr (hs _ hi)
  have hy : Within (keys p.1 1) B := fun _ hi => mem_keys.mpr (hs _ hi)
  have hp : Zeros (keys p.2 0) (ft q (A+B)) := by
    intro i hi
    exact (c22ActualPositiveTransform_crt_channels q w i).1.symm.trans (hz _ (mem_keys.mp hi))
  have hm : Zeros (keys p.2 1) (ft q (A-B)) := by
    intro i hi
    exact (c22ActualPositiveTransform_crt_channels q w i).2.symm.trans (hz _ (mem_keys.mp hi))
  obtain ⟨h₀,h₁,h₂⟩ := pressure_keys hf he
  obtain ⟨ha,hb⟩ := channel_pressure hx hy hp hm h₀ h₁ h₂
  funext i
  change w i = 0
  have hu := site_key i
  rcases parity_cases (c22ActualSiteParity i) with h | h
  · rw [h] at hu
    exact (congrArg w hu).symm.trans (congrFun ha (c22ActualSiteResidue i))
  · rw [h] at hu
    exact (congrArg w hu).symm.trans (congrFun hb (c22ActualSiteResidue i))

/-- No shape or parity relabelling. This includes all ties and
both border equalities in the unforced orientation. -/
theorem rank_of_edge (q : C22ProjectiveRoot) {p : Masks}
    (hf : Fits p) (he : ¬ Interior p) :
    (c22OrderedFourierMinor q p.1 p.2).rank = p.1.card := by
  have h : LinearIndependent ℂ (c22OrderedFourierMinor q p.1 p.2).row := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have hw := interior_or_zero hf he _ (zeroFill_supported p.1 x)
      (zeroFill_transform q p.1 p.2 x hx)
    have hi := congrFun hw i.val
    rw [zeroFill,dite_eq_left i.property] at hi
    exact hi
  exact h.rank_matrix.trans (Fintype.card_coe p.1)

theorem edge_full (q : C22ProjectiveRoot) : EdgeFull q := by
  intro p _ hf hn
  exact rank_of_edge q hf (fun h => hn ⟨h.1.le,h.2.le⟩)

theorem directed_shape {q : C22ProjectiveRoot} {m n s : ℕ} {z : ℤ}
    (hm : m ≤ s) (hn : s ≤ n) (hs : s ≤ 22)
    (hb : n = s ∨ s = 11)
    (hc : ∀ T ∈ squareMasks s, m < n → Caps q (sites T) (ports s T))
    (hz : (∑ T ∈ squareMasks s, localMoment q m n s T) =
      (multiplicity m n s : ℤ) * z) :
    (∑ p ∈ shape m n, if Fits p then c22LiteralResidualSignedDeficit q p else 0) =
      (-1 : ℤ)^(m+n) * z :=
  checked_shape (edge_full q) hm hn hs hb hc hz

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
