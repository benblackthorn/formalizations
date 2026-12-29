module

public import Cyc22SquareParadeDraw
public import Cyc22SquareCarrierWaveGeometry

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

theorem draw_against {l : Bool} {U : Shore} {X : Finset Key}
    (inside : ∀ x∈X,label l x∈U) (u : Key → ℂ) (g : Site → ℂ) :
    (∑ i∈U,draw l X u i*g i) = ∑ x∈X,u x*g (label l x) := by
  simp only [draw,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x h
  rw [Finset.sum_eq_single (label l x)]
  · rw [ite_eq_left rfl]
  · intro i _ ne
    rw [ite_eq_right ne.symm,zero_mul]
  · exact fun miss => (miss (inside x h)).elim

/-- Combination of two labelled layers with a relative parity sign. -/
@[expose] noncomputable def bundle (l f : Bool) (X Y : Finset Key)
    (u v : Key → ℂ) (i : Site) :=
  draw l X u i+factorBit true f*draw (!l) Y v i

theorem split_bundle {l : Bool} {U : Shore} {X Y : Finset Key}
    (lo : presents U l X Y) (f : Bool) (u v : Key → ℂ) (g : Site → ℂ) :
    (∑ i : ↥U,bundle l f X Y u v i.val*g i.val)=
      (∑ x∈X,u x*g (label l x))+factorBit true f*∑ y∈Y,v y*g (label (!l) y) := by
  rw [site_sum U (fun i => bundle l f X Y u v i*g i)]
  simp only [bundle,add_mul,mul_assoc,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,draw_against (U:=U) (l:=l) (X:=X) (fun x h => (lo.zero x).mpr h) u g,
    draw_against (U:=U) (l:=(!l)) (X:=Y) (fun y h => (lo.one y).mpr h) v g]

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
