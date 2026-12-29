module

public import RFT31ThreeCountsStatement
import RFT31LagKeyResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60 Mod60.LagKey

private theorem combine_comm (u v : Triple) : combine u v = combine v u := by
  simp only [combine, Nat.add_comm, and_comm]

theorem ordered {X Y : Digits} (h : sameSignatures X Y) :
    ∃ r : Timeˣ, ∀ d : Timeˣ, perLag Y d = perLag X (r*d : Timeˣ) := by
  obtain ⟨r,s,hh⟩ := h
  refine ⟨r,fun d => ?_⟩
  have rows (b : Bool) :
      perRow Y b d = perRow X (toggle s b) (r*d : Timeˣ) := by
    obtain ⟨f,hf⟩ := hh d b
    refine Fintype.sum_equiv f _ _ ?_
    intro j
    rw [hf]
  rw [perLag,perLag,rows false,rows true]
  cases s
  · rfl
  · change combine (perRow X true (r*d : Timeˣ)) (perRow X false (r*d : Timeˣ)) = _
    exact combine_comm _ _

/-- Permutation of the time units by multiplication by one unit. -/
def multiplyUnit (r : Timeˣ) : Timeˣ ≃ Timeˣ where
  toFun d := r*d
  invFun d := r⁻¹*d
  left_inv := by intro d; simp [← mul_assoc]
  right_inv := by intro d; simp [← mul_assoc]

private theorem sum_permuted (r : Timeˣ) (f g : Time → Triple)
    (h : ∀ d : Timeˣ, f d = g (r*d : Timeˣ)) :
    (∑ d : Timeˣ, f d) = ∑ d : Timeˣ, g d :=
  Fintype.sum_equiv (multiplyUnit r) _ _ h

theorem invariant {X Y : Digits} (hx : Mod60.narrow X) (hy : Mod60.narrow Y)
    (h : direct X Y) : score X = score Y := by
  obtain ⟨r,hr⟩ := ordered (signatures hx hy h)
  symm
  exact sum_permuted r (perLag Y) (perLag X) hr

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts
