module

public import Cyc22DigitsLabelCentralReflection
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {X Y : Keys}

/-- x is the omitted majority label, so the actual spectral
argument is y−x, not y+x. No off-diagonal assumption on X,Y. -/
abbrev tone (x y : F) : ℂ := sign (y-x)

theorem tone_swap (x y : F) : tone y x = -tone x y := by
  unfold tone
  rw [← neg_sub y x,sign_neg]

/-- Each selected column has constant tone over the chosen rows. -/
abbrev Flat (X Y : Keys) : Prop :=
  ∀ x ∈ X, ∀ t ∈ X, ∀ y ∈ Y, tone x y = tone t y

theorem no_flat (hx : X.card = 3) (hy : Y.card = 3) (h : Flat X Y) : False := by
  classical
  obtain ⟨x,hx',t,ht,hne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  have hn (y : F) (hY : y ∈ Y) : y-x ≠ 0 := by
    intro e
    have he := h x hx' t ht y hY
    unfold tone at he
    rw [e,sign_zero] at he
    have hyt : y ≠ t := fun f => hne ((sub_eq_zero.mp e).symm.trans f)
    exact sign_ne (sub_ne_zero.mpr hyt) he.symm
  let B : Finset ℂ := {1,-1}
  have hm : Set.MapsTo (tone x) Y B := by
    intro y hY
    exact Finset.mem_insert.mpr ((alternatives (hn y hY)).imp_right
      (fun he => Finset.mem_singleton.mpr he))
  have hc : B.card < Y.card := by
    have hb : B.card ≤ ({(-1 : ℂ)} : Finset ℂ).card + 1 :=
      Finset.card_insert_le _ _
    rw [Finset.card_singleton] at hb
    omega
  obtain ⟨y,hy',z,hz,hne',he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  apply reflection hx hne' (sign_ne (hn y hy'))
  intro i hi
  exact ⟨h i hi x hx' y hy',(h i hi x hx' z hz).trans he.symm⟩

theorem no_flat_columns (hx : X.card = 3) (hy : Y.card = 3)
    (h : ∀ y ∈ Y, ∀ z ∈ Y, ∀ x ∈ X, tone x y = tone x z) : False := by
  apply no_flat hy hx
  intro y vy z vz x vx
  rw [tone_swap x y,tone_swap x z,h y vy z vz x vx]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
