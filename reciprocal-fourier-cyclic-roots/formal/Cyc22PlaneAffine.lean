module

public import Cyc22PlaneTwoSigns

/-! A genuine affine dependence on distinct labels is necessary and sufficient at fixed q. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_difference

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- An affine equation on S with a nonzero normal indexed by the actual three-key set Y. -/
abbrev Coplanar (Y S : Keys) : Prop :=
  ∃ (α : ℂ) (c : Signal), Within Y c ∧ c ≠ 0 ∧ ∀ x ∈ S, α + charge c x = 0

theorem short_ne {q : C22ProjectiveRoot} {X Y : Keys} {A B : Signal}
    {h : F} {ε : Bool} (g : ChannelsAt q X Y (keys (columns h ε) 0)
      (keys (columns h ε) 1) A B) (sx : X.card = 6) : B ≠ 0 := by
  intro he
  have z : Zeros ({0} : Keys)ᶜ (ft q (shift q h A)) := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_singleton] at hx
    rw [actual_law g x hx, he]
    simp [ft_wave, shift, IntegralJet.modulate]
  have e : shift q h A = 0 := prime_cut (shift_within q h g.left) z (by
    rw [sx, Finset.card_compl, ZMod.card, Finset.card_singleton]
    decide)
  have ha : A = 0 := by by_contra hn; exact shift_ne q h hn e
  exact g.nontrivial ⟨ha, he⟩

theorem affine_residual {q : C22ProjectiveRoot} {ε : Bool} {A B : Signal}
    (s : SignedAt q ε A B) :
    ∃ α : ℂ, ∀ x : F, gauss q * A x = α + charge (scale (spin ε) B) x := by
  let H := scale (gauss q) A - charge (scale (spin ε) B)
  have hw : ∀ t : F, t ≠ 0 → ft q H t = 0 := by
    intro t ht
    dsimp only [H]
    rw [ft_difference, ft_scale, charge_read, ft_scale, s t ht]
    ring
  refine ⟨H 0, fun x => ?_⟩
  exact sub_eq_iff_eq_add.mp (show gauss q * A x - charge (scale (spin ε) B) x =
    H 0 from flat_only hw x)

theorem necessary {q : C22ProjectiveRoot} {X Y : Keys} {A B : Signal}
    {h : F} {ε : Bool} (g : ChannelsAt q X Y (keys (columns h ε) 0)
      (keys (columns h ε) 1) A B) (sx : X.card = 6) : Coplanar Y Xᶜ := by
  obtain ⟨α, e⟩ := affine_residual (actual_law g)
  refine ⟨α, scale (spin ε) (shift q h B), scale_within (shift_within q h g.right) _,
    scale_ne (shift_ne q h (short_ne g sx)) (spin_ne ε), ?_⟩
  intro x hx
  have z : shift q h A x = 0 := by
    by_contra n
    exact Finset.mem_compl.mp hx (shift_within q h g.left x n)
  rw [← e x, z, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
