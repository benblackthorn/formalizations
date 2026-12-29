module

public import RFT31NormalizeStatement
import RFT31CyclicFourier
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase

open NinthRoster NinthRoster.CyclicFibre AnchorSlot

variable {u ω t : ℂ} {x : Time → ℂ}

theorem torsionNorm {z : ℂ} (hz : IsOfFinOrder z) : ‖z‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one z) hz.orderOf_pos.ne'

theorem normNe {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro e
  rw [e, norm_zero] at hz
  exact zero_ne_one hz

theorem atZero (hx : unitRow x) : fixedZero x 0 = 1 :=
  div_self (unit_ne hx 0)

theorem unitZero (hx : unitRow x) : unitRow (fixedZero x) := by
  intro j
  rw [fixedZero, norm_div, hx j, hx 0, div_one]

theorem sameLag (hx : x 0 ≠ 0) :
    CyclicFibre.period (fixedZero x) = CyclicFibre.period x := by
  funext h
  apply Finset.sum_congr rfl
  intro j _
  exact div_div_div_cancel_right₀ hx _ _

theorem sameIndividual (hw : IsPrimitiveRoot ω 26) (hx : x 0 ≠ 0) :
    BoundaryFibre.profile (forward ω) (backward ω) (fixedZero x) =
    BoundaryFibre.profile (forward ω) (backward ω) x := by
  funext k
  rw [profile_transform hw, profile_transform hw, sameLag hx]

theorem sameMates (hx : unitRow x) : mates (fixedZero x) = mates x := by
  apply Set.ext
  intro z
  change (z 0 = 1 ∧ isPair (fixedZero x) z) ↔ (z 0 = 1 ∧ isPair x z)
  unfold isPair
  rw [sameLag (unit_ne hx 0)]
  constructor
  · rintro ⟨h0,_,hz,h⟩
    exact ⟨h0,hx,hz,h⟩
  · rintro ⟨h0,_,hz,h⟩
    exact ⟨h0,unitZero hx,hz,h⟩

theorem sameTorsion (hx : unitRow x) :
    torsionMates (fixedZero x) = CongruenceTorus.Indexed.mateFibre x := by
  apply Set.ext
  intro z
  change (z ∈ mates (fixedZero x) ∧ ∀ j, IsOfFinOrder (z j)) ↔ _
  rw [sameMates hx]
  constructor
  · rintro ⟨⟨h0,_,_,h⟩,hz⟩
    exact ⟨h0,hz,h⟩
  · rintro ⟨h0,hz,h⟩
    exact ⟨⟨h0,hx,fun j => torsionNorm (hz j),h⟩,hz⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
