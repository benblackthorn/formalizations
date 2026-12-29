module

public import RFT31SlotProfile
public import RFT31GraphDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot

open NinthRoster

variable {u t ξ ω : ℂ} {i : Fin 29} {b : Bool}

open CyclicFibre

variable {x y z : Time → ℂ}

theorem unit_member (hu : IsPrimitiveRoot u 3) (ht : ‖t‖ = 1)
    (i : Fin 29) (b : Bool) : unitRow (member i b u t) := by
  intro j
  have he := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by decide)
  rw [member, shore, original, start, norm_mul, norm_pow, norm_zpow, he, ht,
    one_pow, one_zpow, one_mul]

theorem zero_lag (hx : unitRow x) : CongruenceTorus.lag x 0 = ∑ _ : Time, (1 : ℂ) := by
  exact Finset.sum_congr rfl fun j _ => by rw [add_zero, div_self (unit_ne hx j)]

theorem comparison (hy : unitRow y) (hz : unitRow z)
    (hm : CongruenceTorus.Indexed.mating x y)
    (hn : CongruenceTorus.Indexed.mating x z) : CongruenceTorus.lag z = CongruenceTorus.lag y := by
  funext k
  by_cases hk : k = 0
  · subst k
    rw [zero_lag hz, zero_lag hy]
  · exact add_left_cancel ((hn k hk).trans (hm k hk).symm)

theorem reciprocal_rows (hω : IsPrimitiveRoot ω 26) (hx : unitRow x) (hy : unitRow y)
    (hm : CongruenceTorus.Indexed.mating x y) (z : Time → ℂ) :
    z ∈ mates x ↔ unitRow z ∧ z ∈ actual ω
      (BoundaryFibre.profile (forward ω) (backward ω) y) := by
  constructor
  · rintro ⟨h0, _, hz, hn⟩
    have he := comparison hy hz hm hn
    refine ⟨hz, h0, unit_ne hz, fun k => ?_⟩
    rw [profile_transform hω, profile_transform hω]
    exact congrFun (congrArg (CongruenceTorus.transform ω) he) k
  · rintro ⟨hz, h0, _, he⟩
    have hh : CongruenceTorus.lag z = CongruenceTorus.lag y := by
      apply CongruenceTorus.transform_injective hω
      funext k
      have h := he k
      rw [profile_transform hω, profile_transform hω] at h
      exact h
    refine ⟨h0, hx, hz, fun k hk => ?_⟩
    change CongruenceTorus.lag x k + CongruenceTorus.lag z k = -2
    rw [hh]
    exact hm k hk

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.AnchorSlot
