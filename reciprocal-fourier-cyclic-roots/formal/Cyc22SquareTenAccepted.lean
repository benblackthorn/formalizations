module

public import Cyc22SquareTenDrift
public import Cyc22SquareTenBuckets
public import Cyc22EraseFourFit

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

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- A and V remain the original physical label sets. Repeated keys are on A. -/
@[expose] noncomputable def chart (t r k : Bool) (w : Frame.MapKey) (u : Frame.K) : Cell :=
  (Frame.put r (Frame.move w (panel t)),Frame.put k (Frame.move (u,0) splitZero))

theorem physical_sizes (t r k : Bool) (w : Frame.MapKey) (u : Frame.K) :
    let p := chart t r k w u
    p.1.card = 10 ∧ p.2.card = 10 ∧ low p.1 = minor t ∧ low p.2 = 5 ∧
    shared p.1 = minor t ∧ shared p.2 = 0 ∧ fitsBoth p := by
  let A := Frame.put r (Frame.move w (panel t))
  let V := Frame.put k (Frame.move (u,0) splitZero)
  obtain ⟨ar,al,as'⟩ := row_sizes t r w
  obtain ⟨vr,vl,vs⟩ := col_sizes k (u,0)
  refine ⟨ar,vr,al,vl,as',vs,?_⟩
  have ah : high A + minor t = 10 := by
    obtain ⟨α,β,_⟩ := layer_read A
    rw [← β,al] at α
    exact α.trans ar
  have vh : high V + 5 = 10 := by
    obtain ⟨α,β,_⟩ := layer_read V
    rw [← β,vl] at α
    exact α.trans vr
  have m : minor t ≤ 3 := by cases t <;> decide
  change high A + shared V ≤ max A.card V.card ∧ high V + shared A ≤ max A.card V.card
  change A.card = 10 at ar
  change V.card = 10 at vr
  change shared A = minor t at as'
  change shared V = 0 at vs
  rw [ar,vr,max_self,as',vs]
  omega

theorem read_directed {q : ℂ} (hq : IsPrimitiveRoot q 22) {p : Cell}
    (a : p.1.card = 10) (b : p.2.card = 10) (fit : fitsBoth p)
    (lt : low p.1 < low p.2) (del : every q p.2 p.1) : p ∈ plate q := by
  have ne : p.1.Nonempty := Finset.card_pos.mp (by rw [a]; decide)
  have d := (delete_iff ne).mp del
  have rev := turn q p (a.trans b.symm)
  change (subFourier q p.2 p.1).rank = (subFourier q p.1 p.2).rank at rev
  rw [rev,a] at d
  have second : p ∈ twiceLost q 10 :=
    Finset.mem_filter.mpr ⟨(loss_iff q 10 p).mpr ⟨a,b,fit,by omega⟩,d⟩
  rcases (both hq p).mp second with h|h
  · exact h
  · have w := ((plate_iff q p.swap).mp h).1
    have no := (selected_sizes ((selected_original 10 p.swap).mp w).1).2.2.1
    change low p.2 < low p.1 at no
    omega

/-- Rank eight at the original q, both physical bits, every affine row
frame and every actual column hole. No modular-zero converse. -/
theorem accepted {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (t r k : Bool) (w : Frame.MapKey) (u : Frame.K) :
    chart t r k w u ∈ bucket q (minor t) 5 0 := by
  obtain ⟨a,b,l,j,_,s,f⟩ := physical_sizes t r k w u
  have d := (drift_iff hq u k splitZero _).mp (base_delete hq t r k w)
  have lt : minor t < 5 := by cases t <;> decide
  rw [bucket,Finset.mem_filter]
  exact ⟨read_directed hq (p := chart t r k w u) a b f (by rw [l,j]; exact lt) d,l,j,s⟩

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
