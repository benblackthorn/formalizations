module

public import Cyc22DigitsLabelCentralRectangle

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

variable {X Y : Keys} {q : C22ProjectiveRoot} {a : F}

/-- Linear dependence of the two restricted columns. -/
abbrev FullPair (q : C22ProjectiveRoot) (a : F) (X : Keys) (y z : F) : Prop :=
  ∃ u v : ℂ, ¬(u = 0 ∧ v = 0) ∧
    ∀ x ∈ X, entry q a x y * u + entry q a x z * v = 0

theorem full_grid (hx : X.card = 3) (hy : Y.card = 3) (ha : a ≠ 0)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → FullPair q a X y z) : False := by
  have hr (x : F) (hX : x ∈ X) (t : F) (ht : t ∈ X)
      (y : F) (hY : y ∈ Y) (z : F) (hz : z ∈ Y) :
      tone x y + tone t z = tone x z + tone t y ∧
      tone x y * tone t z = tone x z * tone t y := by
    by_cases he : y = z
    · rw [he]
      exact ⟨rfl,rfl⟩
    obtain ⟨u,v,hn,h⟩ := hp y hY z hz he
    exact rectangle ha (eliminate hn (h _ hX) (h _ ht))
  apply no_flat hx hy
  intro x hX t ht y hY
  by_contra hn
  have sameX (z : F) (hz : z ∈ Y) : tone x z = tone x y := by
    obtain ⟨hs,hm⟩ := hr x hX t ht y hY z hz
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [← sub_eq_zero]
    calc
      _ = tone x y * (tone x z + tone t y - tone x y) - tone x z * tone t y := by ring
      _ = 0 := by rw [← hs,add_sub_cancel_left,hm,sub_self]
  apply no_flat_columns hx hy
  intro v hv w hw i hi
  have hh := (hr x hX i hi w hw v hv).1
  rw [sameX w hw,sameX v hv] at hh
  exact add_left_cancel hh

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
