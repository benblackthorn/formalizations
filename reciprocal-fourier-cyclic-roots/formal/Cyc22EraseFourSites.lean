module

public import Cyc22EraseFourAddresses
import RFT41C14Select
public import Cyc22EraseFourNormal

public section

open Cyc22.LengthInterface renaming coeff → raw

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- Raw Fourier row applied to a grid function. -/
@[expose] def atRow (q : ℂ) (f : G → ℂ) (i : G) := ∑ j : G, f j * raw q i j

theorem raw_comm (q : ℂ) (i j : G) : raw q i j = raw q j i := by
  unfold raw
  rw [Nat.mul_comm]

/-- Bijection between parity-coordinate pairs and physical grid positions. -/
@[expose] def physical : Bool × F ≃ G where
  toFun p := Split.tag p.1 p.2
  invFun i := Split.peel i
  left_inv p := Split.peel_tag p.1 p.2
  right_inv i := Split.tag_peel i

theorem step_ne (w : MapKey) : step w ≠ 0 := by
  have h : ∀ v : Fin 10, fld v.succ ≠ 0 := by decide
  exact h w.2

/-- Affine permutation of the layer field and its explicit inverse. -/
@[expose] def frame (w : MapKey) : F ≃ F where
  toFun t := aff w t
  invFun y := (y - fld w.1) * (step w)⁻¹
  left_inv x := by
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    change (fld w.1 + step w * x - fld w.1) * (step w)⁻¹ = x
    rw [add_sub_cancel_left, mul_comm (step w) x, mul_assoc, mul_inv_cancel₀ (step_ne w), mul_one]
  right_inv y := by
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    change fld w.1 + step w * ((y - fld w.1) * (step w)⁻¹) = y
    rw [mul_left_comm (step w), mul_inv_cancel₀ (step_ne w), mul_one]
    ring

theorem bit_sum (b : Bool) (f : G → ℂ) :
    (∑ i : G, f i) = (∑ t : F, f (Split.tag b t)) + ∑ t : F, f (Split.tag (!b) t) := by
  have h := (Equiv.sum_comp physical f).symm
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at h
  cases b
  · exact h.trans (add_comm _ _)
  · exact h

theorem scaled_sum (w : MapKey) (b : Bool) (f : G → ℂ) :
    (∑ i : G, f i) =
      (∑ t : F, f (Split.tag b (aff w t))) + ∑ t : F, f (Split.tag (!b) (aff w t)) := by
  have h (a : Bool) : (∑ t : F, f (Split.tag a t)) =
      ∑ t : F, f (Split.tag a (aff w t)) :=
    (Equiv.sum_comp (frame w) (fun t => f (Split.tag a t))).symm
  rw [bit_sum b, h b, h (!b)]

theorem positions (b : Bool) (i : G) :
    (∃ x : Frame.K, i = Split.tag b x) ∨ (∃ x : Frame.K, i = Split.tag (!b) x) := by
  have alt : ∀ a d : Bool, a = d ∨ a = (!d) := by decide
  rcases alt (Split.peel i).1 b with h | h
  · left
    exact ⟨(Split.peel i).2, by rw [← h, Split.tag_peel]⟩
  · right
    exact ⟨(Split.peel i).2, by rw [← h, Split.tag_peel]⟩

theorem mapped_positions (w : MapKey) (b : Bool) (i : G) :
    (∃ x : Frame.K, i = Split.tag b (aff w x)) ∨ (∃ x : Frame.K, i = Split.tag (!b) (aff w x)) := by
  have e (d : Bool) (t : Frame.K) : Split.tag d t = Split.tag d (aff w ((frame w).symm t)) :=
    congrArg (Split.tag d) ((frame w).apply_symm_apply t).symm
  rcases positions b i with ⟨t, h⟩ | ⟨t, h⟩
  · exact Or.inl ⟨(frame w).symm t, h.trans (e _ t)⟩
  · exact Or.inr ⟨(frame w).symm t, h.trans (e _ t)⟩

open RF.T41.Fourteen.Newton renaming opp → other

theorem long_at (b : Bool) (p : LayerPair) (i : Frame.K) :
    Split.tag b i ∈ put b p ↔ i ∉ p.1 := by
  rw [← Split.in_layer, read_bit, ite_eq_left rfl, Finset.mem_compl]

theorem short_at (b : Bool) (p : LayerPair) (i : Frame.K) :
    Split.tag (!b) i ∈ put b p ↔ i ∈ p.2 := by
  rw [← Split.in_layer, read_bit, ite_eq_right (other b)]

theorem image_at (w : MapKey) (S : Finset Frame.K) (x : Frame.K) :
    aff w x ∈ S.image (aff w) ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    exact (affine_inj w e) ▸ hy
  · exact fun h => Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem wide_long (r s : Bool) (w : MapKey) (x : Frame.K) :
    Split.tag r (aff w x) ∈ wider r s w ↔ x ∉ (row s).1 := by
  rw [wider, long_at]
  exact not_congr (image_at w _ _)

theorem wide_short (r s : Bool) (w : MapKey) (x : Frame.K) :
    Split.tag (!r) (aff w x) ∈ wider r s w ↔ x ∈ (row s).2 := by
  rw [wider, short_at]
  exact image_at w _ _

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
end
