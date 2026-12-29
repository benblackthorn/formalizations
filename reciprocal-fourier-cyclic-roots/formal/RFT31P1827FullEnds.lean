module

public import RFT31P1827LabelledPower
public import RFT31MotionScope
import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open P26Certificate (letter color height)
open CyclicFibre
open LaurentImages
open ThreePower.Circle.Finite29 (tone)
open ThreePower.Circle.Finite29.AnchorSlot (word member)

/-- The two original zero-based slots: no move or orbit replacement. -/
abbrev slot (second : Bool) : Fin 29 := if second then 26 else 17

theorem signedDigits (second b : Bool) (j : Time) :
    tone (word (slot second) b) j.val = color (slot second) b j ∧
    ThreePower.Circle.Finite29.height (word (slot second) b) j = height (slot second) b j := by
  refine P17.time_cases (P := fun k =>
    tone (word (slot second) b) k.val = color (slot second) b k ∧
    ThreePower.Circle.Finite29.height (word (slot second) b) k = height (slot second) b k) ?_ j
  intro i
  cases second <;> cases b <;> fin_cases i <;> decide

theorem original_member (second b : Bool) (u t : ℂ) :
    member (slot second) b u t = letter (slot second) b u t := by
  funext j
  change u ^ tone (word (slot second) b) j.val *
      t ^ ThreePower.Circle.Finite29.height (word (slot second) b) j =
    u ^ color (slot second) b j * t ^ height (slot second) b j
  rw [(signedDigits second b j).1, (signedDigits second b j).2]

theorem first_letter (second b : Bool) (u t : ℂ) : letter (slot second) b u t 0 = 1 := by
  have C : color (slot second) b 0 = 0 := by
    cases second
    · exact (time_zero b).1
    · exact (time_zero b).2.2.1
  have H : height (slot second) b 0 = 0 := by
    cases second
    · exact (time_zero b).2.1
    · exact (time_zero b).2.2.2
  simp only [letter, C, H, pow_zero, zpow_zero, one_mul]

/-- Both packed members already equal 1 at time zero; the original
normalization is still used and proved to give those same rows. -/
theorem started_eq (second : Bool) (u t : ℂ) :
    started (slot second) u t = fun b => letter (slot second) b u t := by
  funext b j
  change member (slot second) b u t j / member (slot second) b u t 0 =
    letter (slot second) b u t j
  rw [original_member, first_letter, div_one]

theorem opposite_mates (second b : Bool) {u t : ℂ} (hu : IsPrimitiveRoot u 3)
    (ht : ‖t‖ = 1) :
    letter (slot second) (!b) u t ∈ mates (letter (slot second) b u t) := by
  have htn : t ≠ 0 := by
    intro e
    simp [e] at ht
  refine ⟨first_letter second (!b) u t, unitRow_letter (slot second) b hu ht,
    unitRow_letter (slot second) (!b) hu ht, ?_⟩
  intro h hh
  cases second
  · change (∑ j, letter 17 b u t (j + h) / letter 17 b u t j) +
      (∑ j, letter 17 (!b) u t (j + h) / letter 17 (!b) u t j) = -2
    rw [literalLag18 b h hu htn, literalLag18 (!b) h hu htn]
    cases b <;> simp [lagPolynomial, hh, a18, signed] <;> ring
  · change (∑ j, letter 26 b u t (j + h) / letter 26 b u t j) +
      (∑ j, letter 26 (!b) u t (j + h) / letter 26 (!b) u t j) = -2
    rw [literalLag27 b h hu htn, literalLag27 (!b) h hu htn]
    cases b <;> simp [lagPolynomial, hh, a27one, a27two, a18, signed] <;> ring

/-- The only input left is the subset screen on each actual shore's
power, not a finiteness premise, pooled spectrum, or substituted row. -/
theorem fullEnds_of_passes (second : Bool) {u ω t : ℂ} (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1)
    (screen : ∀ b : Bool, P17.passes (actualPower (slot second) b u ω t)) :
    fullEnds ω (started (slot second) u t) := by
  rw [started_eq]
  intro b
  have hm := opposite_mates second b hu ht
  have hw (k : Time) : weights ω (letter (slot second) (!b) u t) k =
      actualPower (slot second) (!b) u ω t k :=
    actual_profile (slot second) (!b) hu ht ω k
  have hf : full ω (weights ω (letter (slot second) (!b) u t)) := by
    rw [funext hw]
    exact finite_of_passes hω (screen (!b))
  have he := mate_iff hω hm
    (w := weights ω (letter (slot second) (!b) u t)) (fun _ => rfl)
  exact ⟨first_letter second b u t, hm, hf, he, finite_mates hf he⟩

theorem norm_of_mu12 {t : ℂ} (ht : t^12 = 1) : ‖t‖ = 1 := by
  have e : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨12, by decide, ht⟩
  exact (IsPrimitiveRoot.orderOf t).norm'_eq_one e.orderOf_pos.ne'

/-- The inside-μ12 P18 assembly, pending the exact scalar test. -/
theorem fullEnds18_of_mu12_passes {u ω t : ℂ} (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (ht : t^12 = 1)
    (screen : ∀ b : Bool, P17.passes (actualPower 17 b u ω t)) :
    fullEnds ω (started (17 : Fin 29) u t) :=
  fullEnds_of_passes false hu hω (norm_of_mu12 ht) screen

/-- The inside-μ12 P27 assembly, pending the exact scalar test. -/
theorem fullEnds27_of_mu12_passes {u ω t : ℂ} (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (ht : t^12 = 1)
    (screen : ∀ b : Bool, P17.passes (actualPower 26 b u ω t)) :
    fullEnds ω (started (26 : Fin 29) u t) :=
  fullEnds_of_passes true hu hω (norm_of_mu12 ht) screen

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
