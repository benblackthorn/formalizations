module

import Cyc22PaleyBandSixUpperTieCosets
public import Cyc22PaleyBandSixUpperRimHighs
public import Cyc22PaleyBandSixResidueJoin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

variable {U V : Shore} {M P : Keys} {a b c d s A B : F} {f g : Tape}

/-- The quartic sign pattern is not enough for the Paley re-entry;
the grade-five guard is passed on the same scaled masks. -/
theorem paley_family (z k : F) (i : Fin 5) (r t : Bool) (hm : M.card = 5)
    (x : Quintic M 0 0 b c d) (hp : P.card = 4) (hd : Disjoint P short)
    (p : Quartic P s A s B) (v : Initial f s A B) (h : FiveLaw P short 0 0 b c d f g) :
    (facing (arcs z (fourRay i)⁻¹ M) {z} r,
      facing (arcs k (fourRay i) P) (shorter k (fourRay i)) t) ∈ Residues.family := by
  obtain ⟨u,rfl⟩ := paley_highs hm x hp hd p v h
  obtain ⟨_,rfl,_⟩ := Tied.pure hm x
  have hx : Quintic M 0 0 b (6*0*b) d := by simpa only [mul_zero,zero_mul] using x
  obtain ⟨w,hw⟩ := Tied.anchored z (inv_ne_zero (four_ray_ne i)) hm hx
  rw [hw,Residues.family,Finset.mem_product]
  exact ⟨Finset.mem_image.mpr ⟨(z,w,r),Finset.mem_univ _,rfl⟩,
    Finset.mem_image.mpr ⟨(k,i,u,t),Finset.mem_univ _,rfl⟩⟩

/-- Five-row and four-column constraints with nonzero leading quintic parameter. -/
structure NonPaley (M P : Keys) (a b c d A B : F) (f g : Tape) : Prop where
  nonzero : a ≠ 0
  rows : M.card = 5
  cols : P.card = 4
  apart : Disjoint P short
  row_poly : Quintic M 0 a b c d
  col_poly : Quartic P 0 A 0 B
  start : Initial f 0 A B
  law : FiveLaw P short 0 a b c d f g

theorem classify {q : C22ProjectiveRoot} (p : (U,V) ∈ live q)
    (hu : majority U = 5) (hv : majority V = 4) :
    (U,V) ∈ Residues.family ∨
    ∃ (z k : F) (i : Fin 5) (r t : Bool) (M P : Keys) (a b c d A B : F) (f g : Tape),
      U = facing (arcs z (fourRay i)⁻¹ M) {z} r ∧
      V = facing (arcs k (fourRay i) P) (shorter k (fourRay i)) t ∧
      NonPaley M P a b c d A B f g := by
  obtain ⟨z,k,i,r,t,M,P,hU,hV,hm,hp,hd,hh,_⟩ := chamber_five_four p hu hv
  obtain ⟨m,a,b,c,d,f,g,x,w⟩ := ready_five hm hh
  obtain ⟨s,A,l,B,y⟩ := quartic_of hp
  obtain ⟨he,v⟩ := sign_cut hp y w
  subst l
  obtain ⟨rfl,alt⟩ := order_two_cut (joint hp hd y) v w
  by_cases ha : a = 0
  · subst a
    left
    rw [hU,hV]
    exact paley_family z k i r t hm x hp hd y v w
  · have hs := alt.resolve_left ha
    subst s
    exact .inr ⟨z,k,i,r,t,M,P,a,b,c,d,A,B,f,g,hU,hV,ha,hm,hp,hd,x,y,v,w⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
