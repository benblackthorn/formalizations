module

public import Cyc22EraseLiveThreeEntry
public import Cyc22EraseLiveThreeTail

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts

theorem high_center (l r t s : Triad) :
    m 8 (blade l r (core t) (core s)) =
      -840*scale0 t s*(scale0 l r*d2 l r t s) ∧
    m 9 (blade l r (core t) (core s)) =
      756*scale0 t s*(scale0 l r*d3 l r t s) ∧
    m 10 (blade l r (core t) (core s)) =
      1260*scale0 t s*(scale0 l r*d4 l r t s) := by
  have ct : mass (core t)=0 := centered _
  have cs : mass (core s)=0 := centered _
  obtain ⟨a,b,c,d⟩ := digits ct l.2 l.1
  obtain ⟨e,f,g,h⟩ := digits cs r.2 r.1
  have ls := low l.2 (core t) l.1
  have rs := low r.2 (core s) r.1
  rw [gain_prod l,det_core] at b c d
  rw [gain_prod r,det_core] at f g h
  unfold blade scale0
  refine ⟨?_,?_,?_⟩
  · rw [eighth ls rs,third l,third r,det_core,det_core,a,b,e,f]
    change _ = -840 * _ * (_ * (E l.2 (core t) l.1 + E r.2 (core s) r.1))
    ring
  · rw [ninth ls rs a e,third l,third r,det_core,det_core,c,g]
    change _ = 756 * _ * (_ * (J l.2 (core t) l.1 + J r.2 (core s) r.1))
    ring
  rw [tenth ls rs a e,third l,third r,det_core,det_core,b,f,d,h]
  change _ = 1260 * _ * (_ * (2*(E l.2 (core t) l.1 + E r.2 (core s) r.1)^2 +
    E l.2 (core t) l.1 * E r.2 (core s) r.1))
  ring

theorem high_free (l r t s : Triad) :
    m 8 (blade l r t s) = -840*scale0 t s*(scale0 l r*probe8 l r t s) ∧
    m 9 (blade l r t s) = 756*scale0 t s*(scale0 l r*probe9 l r t s) ∧
    m 10 (blade l r t s) = 1260*scale0 t s*(scale0 l r*probe10 l r t s) := by
  obtain ⟨a,z⟩ := Mix.initial l r (core t) (core s)
  have k : scale0 (core t) (core s) = scale0 t s := by
    simp only [scale0,det_core]
  rw [k] at a
  have ct : mass (core t)=0 := centered _
  have cs : mass (core s)=0 := centered _
  rw [ct,cs,mul_zero,mul_zero,zero_add,mul_zero,mul_zero] at z
  obtain ⟨u,v,w⟩ := high_center l r t s
  have lowset : Below (blade l r (core t) (core s)) := below (low _ _ _) (low _ _ _)
  rw [reduce l r t s]
  refine ⟨?_,?_,?_⟩
  · rw [tail8 lowset z,a,u,probe8]; ring
  · rw [tail9 lowset z,a,u,v,probe9]; ring
  · rw [tail10 lowset z,a,u,v,w,probe10]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
