module

public import Cyc22L198FixedLabel
public import Cyc22L198MaskCensus
public import Cyc22L198FrequencyGauge

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (coeff subFourier wave ExactSupport Lines freqZeros Live roster)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected reflectedComplement wave_inverse wave_reverse wave_read u0)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (K dim read_rank)
open CompareAtlas (primitive)
noncomputable section
variable {I V : Finset G} {w h : Vec} {d : Weight}

theorem read_scaled {a b : ℂ} (line : Lines zeta I V h w) (na : a ≠ 0) (nb : b ≠ 0) :
    reads ((fun i => a * wave zeta w i),
      Sum.elim (fun i => b * h i) (fun j => b * u0 zeta h j)) (address (I,V)) := by
  obtain ⟨pr,du⟩ := normalized_axes line na nb
  rw [F_read] at pr
  refine ⟨pr,?_⟩
  rintro (i | j)
  · exact du (.inl i)
  have e := du (.inr j)
  change b * covector h (.inr j) ≠ 0 ↔ _ at e
  rw [co_freq] at e
  exact e

end
end RF.CyclicRootRoles.At22.Literal

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
open scoped Classical
open RF.CyclicRootRoles.At22 (zeta atBoundary localUnitLength labels reads Mask)
open RF.CyclicRootRoles.At22.FixChart (alpha beta speed)
open RF.CyclicRootRoles.At22.Literal (roster_iff read_scaled fixed_gauge fixed_label)
local notation "maskAddress" => RF.CyclicRootRoles.At22.Literal.address
attribute [local irreducible] roster labels
noncomputable section
variable {k : ↥(roster zeta)} {h w a : G → ℂ} (c : Choice zeta k h w) (j : G)

theorem literal_mark (data : radialData zeta k h w a) (b : charge c ≠ 0) :
    atBoundary (speed c) c.L (.inl c.I) (originalPair c) ∧
    reads (originalPair c) (maskAddress k.val) ∧
    (∃! r : Mask, r ∈ labels ∧ reads (originalPair c) r) ∧
    (∃! z : RF.CyclicRootRoles.At22.Pair,
      atBoundary (speed c) c.L (.inl c.I) z ∧ reads z (maskAddress k.val)) ∧
    localUnitLength (speed c) c.L (.inl c.I) (originalPair c) := by
  have r : reads (originalPair c) (maskAddress k.val) :=
    read_scaled data.1 (inv_ne_zero c.nzX) (inv_ne_zero c.nzD)
  have hr : maskAddress k.val ∈ labels := (roster_iff k.val).mpr k.property
  obtain ⟨u,one,_⟩ := one_mark c data b
  exact ⟨u,r,fixed_label hr r,fixed_gauge hr u r,one⟩

theorem literal_frequency (data : radialData zeta k h w a)
    (b : charge c ≠ 0) (hj : u0 zeta h j ≠ 0) :
    atBoundary (speed c) c.L (.inr j) (rightPair c j) ∧
    reads (rightPair c j) (maskAddress k.val) ∧
    (∃! r : Mask, r ∈ labels ∧ reads (rightPair c j) r) ∧
    (∃! z : RF.CyclicRootRoles.At22.Pair,
      atBoundary (speed c) c.L (.inr j) z ∧ reads z (maskAddress k.val)) ∧
    localUnitLength (speed c) c.L (.inr j) (rightPair c j) := by
  have r : reads (rightPair c j) (maskAddress k.val) :=
    read_scaled data.1 (inv_ne_zero c.nzX) (inv_ne_zero hj)
  have hr : maskAddress k.val ∈ labels := (roster_iff k.val).mpr k.property
  obtain ⟨u,one,_⟩ := frequency_mark c j data b hj
  exact ⟨u,r,fixed_label hr r,fixed_gauge hr u r,one⟩

end
end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
