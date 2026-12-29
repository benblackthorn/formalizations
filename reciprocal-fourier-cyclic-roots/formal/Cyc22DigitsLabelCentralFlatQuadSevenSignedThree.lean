module

public import Cyc22DigitsLabelCentralFlatQuadSevenMeasures

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

theorem gauged_back (q : C22ProjectiveRoot) {t : Quartet} (ht : Separated t) :
    Gate q (-slots t) (lens q (translate (opposite t))).det (gauged (opposite t)) := by
  rw [← opposite_slots]
  exact gauged_gate q (opposite_ok ht)

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {r s u h k l : F}

theorem marked_product (D J : Keys) (x v : F) :
    Trio (stripeSeries D J x * stripeSeries D J v) (mark D J x * mark D J v) 0 0 := by
  simpa only [mul_zero,zero_mul,add_zero] using (marked D J x).even_mul (marked D J v)

theorem one_swing (f : Frame Y T D J) (w : Singular q Y T D J)
    (hr : r ∈ J \ D) (hs : s ∈ J \ D) (hu : u ∈ J \ D)
    (hh : D \ J = {h,k,l}) (j : Fin 3) :
    (∑ x, mark D J x * swing Y T ![r,s,u,x] ![h,k,l,x] j) = 0 := by
  obtain ⟨y,hy,ey⟩ := quartet f.y
  obtain ⟨t,ht,et⟩ := quartet f.t
  have iy : Indexed (slots y) Y := Eq.trans (slots_cover y) ey
  have it : Indexed (slots t) T := Eq.trans (slots_cover t) et
  have he := Scaled.sum _ _ (fun x =>
    (weights f hy ht iy it ![r,s,u,x] ![h,k,l,x]).times (marked D J x))
  exact he.all (one_read f w iy it (gauged_gate q hy) (gauged_back q ht) hr hs hu hh) j

theorem two_swing (f : Frame Y T D J) (w : Singular q Y T D J)
    (hr : r ∈ J \ D) (hs : s ∈ J \ D) (hh : D \ J = {h,k}) (j : Fin 3) :
    (∑ x, ∑ v, mark D J x * mark D J v * swing Y T ![r,s,x,v] ![h,k,x,v] j) = 0 := by
  obtain ⟨y,hy,ey⟩ := quartet f.y
  obtain ⟨t,ht,et⟩ := quartet f.t
  have iy : Indexed (slots y) Y := Eq.trans (slots_cover y) ey
  have it : Indexed (slots t) T := Eq.trans (slots_cover t) et
  have he := Scaled.sum _ _ (fun x => Scaled.sum _ _ (fun v =>
    (weights f hy ht iy it ![r,s,x,v] ![h,k,x,v]).times
      (marked_product D J x v)))
  exact he.all (two_read f w iy it (gauged_gate q hy) (gauged_back q ht) hr hs hh) j

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
