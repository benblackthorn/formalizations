module

public import RFT31P26LiteralPower
public import RFT31MotionScope
import RFT31P17Literal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26

open CyclicFibre
open LaurentImages
open P26Certificate (literalLag26 lagBase signedBeta)
open ThreePower.Circle.Finite29 (tone height)
open ThreePower.Circle.Finite29.AnchorSlot (word member)

/-- The two original packed base-nine rows read exactly the same 52
colour/signed-height slots as the independent literal lag certificate. -/
theorem signedDigits (b : Bool) (j : Time) :
    tone (word 25 b) j.val = P26Certificate.color 25 b j ∧
    height (word 25 b) j = P26Certificate.height 25 b j := by
  refine P17.time_cases (P := fun k =>
    tone (word 25 b) k.val = P26Certificate.color 25 b k ∧
    height (word 25 b) k = P26Certificate.height 25 b k) ?_ j
  intro i
  cases b <;> fin_cases i <;> decide

theorem first_letter (b : Bool) (u t : ℂ) : letter b u t 0 = 1 := by
  cases b <;> change u ^ (0 : Nat) * t ^ (0 : Int) = 1 <;> simp

theorem original_member (b : Bool) (u t : ℂ) : member 25 b u t = letter b u t := by
  funext j
  change u ^ tone (word 25 b) j.val * t ^ height (word 25 b) j =
    u ^ P26Certificate.color 25 b j * t ^ P26Certificate.height 25 b j
  rw [(signedDigits b j).1, (signedDigits b j).2]

/-- Both raw letters at original time zero are already 1; preserve the
original normalization by proving it, not by deleting the operation. -/
theorem started_eq (u t : ℂ) : started (25 : Fin 29) u t = fun b => letter b u t := by
  funext b j
  change member 25 b u t j / member 25 b u t 0 = letter b u t j
  rw [original_member, first_letter, div_one]

theorem opposite_mates (b : Bool) {u t : ℂ} (hu : IsPrimitiveRoot u 3)
    (ht : ‖t‖ = 1) : letter (!b) u t ∈ mates (letter b u t) := by
  have htn : t ≠ 0 := by
    intro h
    simp [h] at ht
  refine ⟨first_letter (!b) u t, unit_letter b hu ht, unit_letter (!b) hu ht, ?_⟩
  intro h hh
  change (∑ j, P26Certificate.letter 25 b u t (j + h) / P26Certificate.letter 25 b u t j) +
    (∑ j, P26Certificate.letter 25 (!b) u t (j + h) / P26Certificate.letter 25 (!b) u t j) = -2
  rw [literalLag26 b h hu htn, literalLag26 (!b) h hu htn]
  cases b <;> simp [lagBase, hh, signedBeta] <;> ring

/-- For each fixed original shore, use the actual opposite individual
profile on the unchanged reciprocal Fourier equations. -/
theorem fullEnds_started (u ω : ℂ) (hu : IsPrimitiveRoot u 3)
    (hω : IsPrimitiveRoot ω 26) (t : ℂ) (ht : IsOfFinOrder t) :
    fullEnds ω (started (25 : Fin 29) u t) := by
  have htn := (IsPrimitiveRoot.orderOf t).norm'_eq_one ht.orderOf_pos.ne'
  rw [started_eq]
  intro b
  have hm := opposite_mates b hu htn
  have hw (k : Time) : weights ω (letter (!b) u t) k = power (!b) u ω t k :=
    CyclicFibre.unit_profile (unit_letter (!b) hu htn) ω k
  have hf : full ω (weights ω (letter (!b) u t)) := by
    rw [funext hw]
    exact finite_of_passes hω (passes_all_torsion (!b) hu hω ht)
  have he := mate_iff hω hm (w := weights ω (letter (!b) u t)) (fun _ => rfl)
  exact ⟨first_letter b u t, hm, hf, he, finite_mates hf he⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26
