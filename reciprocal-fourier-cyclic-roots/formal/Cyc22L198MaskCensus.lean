module

public import Cyc22L198MaskAxes

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (coeff subFourier wave ExactSupport Lines freqZeros Live roster)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected reflectedComplement wave_inverse wave_reverse wave_read u0)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (K dim read_rank)
open CompareAtlas (primitive)
noncomputable section
attribute [local irreducible] labels roster
variable {I V : Finset G} {w h : Vec} {d : Weight}

/- This is an equivalence of the actual two ordered finite sets.
   It has no numerical, radial, pencil or control-stream premise. -/
theorem roster_iff (p : Mask) : address p ∈ labels ↔ p ∈ roster zeta := by
  rcases p with ⟨A,B⟩
  rw [live_address]
  simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨from_circuit, of_live⟩

theorem labels_iff (r : Mask) : r ∈ labels ↔ address r ∈ roster zeta := by
  simpa only [reverse_address] using roster_iff (address r)

/-- Equivalence between the indexed roster and the literal mask addresses. -/
@[expose] def addresses : ↥(roster zeta) ≃ ↥labels where
  toFun k := ⟨address k.val, (roster_iff k.val).mpr k.property⟩
  invFun l := ⟨address l.val, (labels_iff l.val).mp l.property⟩
  left_inv k := Subtype.ext (reverse_address k.val)
  right_inv l := Subtype.ext (reverse_address l.val)

theorem label_card : labels.card = (roster zeta).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr addresses).symm

theorem literal_lines (line : Lines zeta I V h w) :
    zerosAt (address (I,V)) (F w) ∧
    supportAt (address (I,V)) (covector h) := by
  exact ⟨zeros_iff.mpr ⟨line.2.1,line.2.2.2⟩,
    support_iff.mpr ⟨line.1,line.2.2.1⟩⟩

theorem form_scale (a : ℂ) (x : Vec) (m : Mark) :
    form m (a • x) = a * form m x := by
  change (∑ j : G, coefficient m j * (a * x j)) =
    a * (∑ j : G, coefficient m j * x j)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem normalized_axes (line : Lines zeta I V h w) {a b : ℂ} (na : a ≠ 0) (nb : b ≠ 0) :
    zerosAt (address (I,V)) (a • F w) ∧
    supportAt (address (I,V)) (b • covector h) := by
  obtain ⟨pr,du⟩ := literal_lines line
  constructor
  · intro m
    rw [form_scale, mul_eq_zero]
    exact ⟨fun e => (pr m).mp (e.resolve_left na), fun t => Or.inr ((pr m).mpr t)⟩
  intro m
  change b * covector h m ≠ 0 ↔ _
  exact ⟨fun nz => (du m).mp fun e => nz (by rw [e,mul_zero]),
    fun t => mul_ne_zero nb ((du m).mpr t)⟩

end
end RF.CyclicRootRoles.At22.Literal
