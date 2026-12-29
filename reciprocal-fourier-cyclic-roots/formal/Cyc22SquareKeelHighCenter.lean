module

public import Cyc22SquareKeelHighRemainder

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

theorem twin_chart {M N : Finset Key} (m : M.card=5) (n : N.card=4)
    (e : M∩N=Pair.Y) : ∃ a : Twin,a.ok ∧ a.M=M ∧ a.N=N := by
  obtain ⟨x,y,lt,t⟩ := strict_pair n (by rw [←e]; exact Finset.inter_subset_right)
  have k := eleven_keys (M∪N)
  have s := Finset.card_union_add_card_inter M N
  rw [e,show Pair.Y.card=2 by decide] at s
  obtain ⟨H,ord,w⟩ := sort_four (M∪N)ᶜ (by omega)
  let a : Twin := ⟨x,y,H⟩
  have r : a.N=N := t.symm
  have u : a.M=M := by
    change Pair.Y∪(a.N∪H.keys)ᶜ=M
    rw [r,←w]
    exact twin_recover e
  refine ⟨a,?_,u,r⟩
  unfold Twin.ok
  rw [u,r]
  exact ⟨lt,ord,m,n,e,w⟩

theorem twin_preimage {L : Shore} {b : Bool} {M N : Finset Key}
    (hi : presents L b M N) (m : M.card=5) (n : N.card=4) (v : (M∩N).card=2) :
    ∃ (y : HalfFrame) (a : Twin),a.ok ∧
      bed y.1 (travel (halfMap y) a.M) (travel (halfMap y) a.N)=L := by
  obtain ⟨y,bit,f⟩ := half_preimage b v
  obtain ⟨U,h⟩ := back_image (halfMap y) M
  obtain ⟨V,t⟩ := back_image (halfMap y) N
  have mv : U.card=5 := by rw [←moved_card (halfMap y) U,h,m]
  have nv : V.card=4 := by rw [←moved_card (halfMap y) V,t,n]
  have hv : U∩V=Pair.Y := by
    apply travel_cancel (halfMap y)
    rw [move_meet,h,t,f]
  obtain ⟨a,p,r,s⟩ := twin_chart mv nv hv
  refine ⟨y,a,p,?_⟩
  rw [r,s,h,t,bit]
  exact read_bed hi

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
