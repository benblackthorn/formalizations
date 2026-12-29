module

public import Cyc22DigitsLabelCentralFlatJetHollow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (scale_ne)

/-- Cross product of a signed ray and the wave at the hole displacement. -/
abbrev holeWord (q : C22ProjectiveRoot) (h t : F) (y : Labels) (r s : F) :=
  axle (ray y r s) (wave q y (t-h))

/-- Negative lamp factor times the signed point action on the hole word. -/
abbrev holeTerm (q : C22ProjectiveRoot) (h t : F) (y : Labels) (r s : F) :=
  -(lamp q h t * act (point y r) (holeWord q h t y r s))

variable {q : C22ProjectiveRoot} {h t r s : F} {y : Labels} {T : Keys} {x : Vec ℂ}

theorem steady_slot (q : C22ProjectiveRoot) (i : Fin 3) : SteadyVec q (basisSlot i) := by
  intro j
  by_cases he : i = j
  · rw [basisSlot,ite_eq_left he]
    exact steady_one q
  · rw [basisSlot,ite_eq_right he]
    exact ⟨0,fun k _ => map_zero _⟩

theorem hole_axis (hne : h ≠ t) (hy : Clean y) (hx : SteadyVec q x) :
    act x (holeWord q h t y r s) = 0 ↔ axle (ray y r s) x = 0 := by
  rw [holeWord,axle_eval,br_rotate (wave q y (t-h)) x (ray y r s),
    br_swap (wave q y (t-h)) (ray y r s) x,← axle_eval,neg_eq_zero]
  constructor
  · intro he
    by_contra hn
    exact independent hy (sub_ne_zero.mpr hne.symm)
      (SteadyVec.axis (steady_ray q y r s) hx) hn he
  · intro he
    rw [he,act_vanish]

theorem hole_active (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y)
    (hn : ray y r s ≠ 0) : holeWord q h t y r s ≠ 0 := by
  intro hz
  have he (i : Fin 3) : axle (ray y r s) (basisSlot i) = 0 :=
    (hole_axis hne hy (steady_slot q i)).mp (by rw [hz,act_vanish])
  have ha (i j : Fin 3) (hij : j ≠ i) : ray y r s i = 0 := by
    simpa [basisSlot,hij] using axle_minors (he j) i j
  apply hn
  funext i
  fin_cases i
  · exact ha 0 1 (by decide)
  · exact ha 1 2 (by decide)
  · exact ha 2 0 (by decide)

theorem hole_site (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y) (x : F) :
    lamp q h t * act (point y x) (holeWord q h t y r s) + holeTerm q h t y r s = 0 ↔
      x ∈ chord y r s := by
  rw [holeTerm,← sub_eq_add_neg,← mul_sub,← act_minus,mul_eq_zero,
    or_iff_right (show lamp q h t ≠ 0 from scale_ne q (tone_ne _)),chord_mem]
  exact hole_axis hne hy (steady_ray q y r x)

theorem hole_solution (q : C22ProjectiveRoot) (hne : h ≠ t) (hy : Clean y)
    (hn : ray y r s ≠ 0) (he : T ⊆ chord y r s) :
    Hollow q h t y T (holeWord q h t y r s) (holeTerm q h t y r s) :=
  ⟨hole_active q hne hy hn,(axle_kills _ _).2,fun x hx => (hole_site q hne hy x).mpr (he hx)⟩

theorem pinR_gate (q : C22ProjectiveRoot) (b c : Bool)
    (hne : h ≠ t) (ht : T.card = 3) (hy : Clean y) :
    (pairedRow b T (Sites y),pinR c h t) ∈ sectorMasks q 2 ↔ RowLine y T := by
  refine ⟨pinR_only hne ht hy,?_⟩
  rintro ⟨r,_,s,_,hn,hh⟩
  exact (hole_gate q b c hne ht hy).mpr ⟨_,_,
    hole_solution q hne hy hn (fun _ hx => chord_mem.mpr (hh _ hx))⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
