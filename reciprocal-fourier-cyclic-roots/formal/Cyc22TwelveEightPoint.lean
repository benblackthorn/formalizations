module

public import Cyc22TwelveEightRecovery
public import Cyc22PlaneConverse

/-! A single unit point at the original minority key gives the whole signed relation. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {t : F} {δ : Bool} {X : Keys}

theorem point_flat (p : Xᶜ ⊆ Plane.paint t (Plane.mark δ)) :
    Plane.Coplanar {t} Xᶜ := by
  let c : Signal := fun y => if y = t then 1 else 0
  have w : Within {t} c := by
    intro y hy
    apply Finset.mem_singleton.mpr
    by_contra n
    exact hy (ite_eq_right n)
  have unit : c t = 1 := by simp [c]
  have live : c ≠ 0 := by
    intro z
    rw [z, Pi.zero_apply] at unit
    exact zero_ne_one unit
  refine ⟨-Plane.spin δ, c, w, live, ?_⟩
  intro x hx
  have sq := Plane.spin_square δ
  have nz : Plane.spin δ ≠ 0 := by
    intro z
    rw [z, zero_mul] at sq
    exact zero_ne_one sq
  have tone := Plane.positive_tone (Plane.color.mp (p hx))
  have val := mul_left_cancel₀ nz (tone.trans sq.symm)
  rw [Plane.charge_support w, Finset.sum_singleton, unit, one_mul, val, neg_add_cancel]

theorem physical_drop (q : C22ProjectiveRoot) {U : Shore}
    (o : Plane.Oriented U X {t}) (p : Xᶜ ⊆ Plane.paint t (Plane.mark δ))
    (h : F) (ε : Bool) : (c22OrderedFourierMinor q U (Plane.columns h ε)).rank < U.card := by
  obtain ⟨A, B, g⟩ := Plane.sufficient (X := X) (Y := {t}) q h ε (point_flat p)
  have pos := Plane.recover_signs (V := Plane.columns h ε) o g
  rw [loss_sites] at pos
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U (Plane.columns h ε)).rank : ℤ)
    at pos
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
