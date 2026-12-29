module

public import Cyc22PlaneAffine

/-! A full complex witness on every key, then the actual ordered pair at unchanged q. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_sum

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem construct_law (q : C22ProjectiveRoot) (ε : Bool) (α : ℂ) (c : Signal) :
    SignedAt q ε ((fun _ => α) + charge c) (scale (spin ε * gauss q) c) := by
  intro t ht
  rw [ft_sum, flat_zero q α ht, zero_add, charge_read, ft_scale]
  calc
    _ = (spin ε * spin ε) * (signWave t * gauss q * ft q c t) := by
      rw [spin_square, one_mul]
    _ = _ := by ring

theorem sufficient (q : C22ProjectiveRoot) {X Y : Keys} (h : F) (ε : Bool)
    (p : Coplanar Y Xᶜ) :
    ∃ A B : Signal, ChannelsAt q X Y (keys (columns h ε) 0) (keys (columns h ε) 1) A B := by
  obtain ⟨α, c, w, nz, r⟩ := p
  have hw : Within X ((fun _ => α) + charge c) := by
    intro x hx
    by_contra n
    exact hx (r x (Finset.mem_compl.mpr n))
  have hn := scale_ne nz (mul_ne_zero (spin_ne ε) (gauss_ne q))
  exact ⟨_, _, actual_pair h hw (scale_within w _) hn (construct_law q ε α c)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
