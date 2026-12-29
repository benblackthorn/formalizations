module

public import BHP3ListedPoly
public import BHP3SpectralUnpowered
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators

public section

/- First bit selects a cubic; second selects the reciprocal. -/
namespace BHP3Rect.Spectrum.Listed

/-- Two bits select a triple and whether its entries are inverted. -/
abbrev Route := Bits
/-- One of the three roots along a chosen parameter and reciprocal choice. -/
abbrev Dir := Route × Fin 3

/-- Select `z` or its square, then optionally take the fourth power. -/
@[expose] noncomputable def param (z : ℂ) (u : Route) : ℂ :=
  let t := if u.1 then z^2 else z
  if u.2 then t^4 else t

/-- Pick a root from one of the two triples and optionally invert it. -/
@[expose] noncomputable def line (r w : Fin 3 → ℂ) (u : Route) (i : Fin 3) : ℂ :=
  let t := if u.1 then w i else r i
  if u.2 then t⁻¹ else t

/-- Moving eigenvalue with an optional squared fifth-root factor. -/
@[expose] noncomputable def moving (z : ℂ) (r w : Fin 3 → ℂ) (d : Dir) (mate : Bool) : ℂ :=
  if mate then param z d.1 ^ 2 * line r w d.1 d.2 else line r w d.1 d.2

variable {z : ℂ} {r w : Fin 3 → ℂ}

theorem param_fifth (hz : z^5 = 1) (u : Route) : param z u ^ 5 = 1 := by
  rcases u with ⟨b,c⟩
  cases b <;> cases c
  · exact hz
  · exact fifth_power hz 4
  · exact fifth_power hz 2
  · exact fifth_power (fifth_power hz 2) 4

theorem routed (hz : z^5 = 1) (hr : Generic z r) (hw : Generic (z^2) w)
    (u : Route) : Generic (param z u) (line r w u) := by
  rcases u with ⟨b,c⟩
  cases b <;> cases c
  · exact hr
  · exact inverse hz hr
  · exact hw
  · exact inverse (fifth_power hz 2) hw

theorem bool_prod {M : Type*} [CommMonoid M] (f : Bool → M) :
    (∏ i, f i) = f false * f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.prod_insert (by decide : false ∉ ({true} : Finset Bool)), Finset.prod_singleton]

private theorem orders (hz : z^5 = 1) :
    (z^2)^4 = z^3 ∧ (z^4)^4 = z ∧ (z^3)^4 = z^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination z^3 * hz
  · linear_combination z * (z^10 + z^5 + 1) * hz
  · linear_combination z^2 * (z^5 + 1) * hz

theorem route_prod (hz : z^5 = 1) (f : ℂ → Polynomial ℂ) :
    (∏ u : Route, f (param z u)) = orbit z f ∧
    (∏ u : Route, f ((param z u)^4)) = orbit z f := by
  obtain ⟨h,k,l⟩ := orders hz
  constructor
  · rw [Fintype.prod_prod_type, bool_prod, bool_prod, bool_prod]
    change f z * f (z^4) * (f (z^2)*f ((z^2)^4)) = _
    rw [h, orbit]
    ring1
  · rw [Fintype.prod_prod_type, bool_prod, bool_prod, bool_prod]
    change f (z^4) * f ((z^4)^4) * (f ((z^2)^4)*f (((z^2)^4)^4)) = _
    rw [h, k, l, orbit]
    ring1

end BHP3Rect.Spectrum.Listed
