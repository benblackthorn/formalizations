module

public import Order25GapPairLapForm
public import Order25GapPairPotential
import Order25GapPairLapGate
import Mathlib.Algebra.Field.ZMod

public section

/- Integrate the free one-lap charge at the exceptional key.
   Both outgoing lanes are reset there, at each prescribed nonzero unit. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Gauge (partialCost advance spin departure enter_four enter leave)

/-- The cost accumulated from the exceptional fibre up to the current point on the line. -/
def pathCost (z : Params) (s k p r : F) : F :=
  let n := (k-4)/p
  partialCost (leg (small z) (s-n*r) r p) n

theorem path_start (z : Params) (s p r : F) : pathCost z s 4 p r = 0 := by
  simp [pathCost,partialCost]

theorem path_last (z : Params) (a r p : F) (hp : p ≠ 0) :
    pathCost z a 4 p (spin a r) - pathCost z (a-r) (4-p) p r =
    cross (small z) (a-r,4-p) (a,4) := by
  have back : (4-p-4)/p=4 := by
    apply (div_eq_iff hp).mpr
    rw [show (4:F) = -1 by decide]
    ring
  have finish : leg (small z) a r p 4 = cross (small z) (a-r,4-p) (a,4) := by
    unfold leg
    rw [show a+4*r=a-r by rw [show (4:F) = -1 by decide]; ring,
      show 4+4*p=4-p by rw [show (4:F) = -1 by decide]; ring,
      sub_add_cancel,sub_add_cancel]
  have close := shifted_free z a r p
  rw [unfold_lap,finish] at close
  rw [path_start]
  simp only [pathCost,back,show a-r-4*r=a by rw [show (4:F) = -1 by decide]; ring]
  calc
    _ = (partialCost (leg (small z) a r p) 4 + cross (small z) (a-r,4-p) (a,4)) -
          partialCost (leg (small z) a r p) 4 := by rw [close]
    _ = _ := by ring

theorem path_next (z : Params) (s k p r : F) (hp : p ≠ 0) (hk : k+p ≠ 4) :
    pathCost z (s+r) (k+p) p r - pathCost z s k p r =
      cross (small z) (s,k) (s+r,k+p) := by
  let n := (k-4)/p
  let a := s-n*r
  have start : n*p=k-4 := div_mul_cancel₀ _ hp
  have nextKey : (k+p-4)/p=n+1 := by
    apply (div_eq_iff hp).mpr
    rw [add_mul,start]
    ring
  have nz : n+1 ≠ 0 := by
    rw [← nextKey]
    exact div_ne_zero (sub_ne_zero.mpr hk) hp
  have same : s+r-(n+1)*r = a := by unfold a; ring
  have path : leg (small z) a r p n = cross (small z) (s,k) (s+r,k+p) := by
    unfold leg
    rw [show a+n*r=s by unfold a; ring,start,show 4+(k-4)=k by ring]
  simp only [pathCost,nextKey,same]
  exact (advance (leg (small z) a r p) n nz).trans path

theorem path_cross (z : Params) (s k t l : F) (ne : l ≠ k) :
    pathCost z t l (l-k) (departure t l (port l t-port l s)) -
      pathCost z s k (l-k) (t-s) = cross (small z) (s,k) (t,l) := by
  have nz := sub_ne_zero.mpr ne
  by_cases hit : l=4
  · subst l
    rw [enter_four]
    have e := path_last z t (t-s) (4-k) nz
    rw [show t-(t-s)=s by ring,show (4:F)-(4-k)=k by ring] at e
    exact e
  · rw [enter s t l hit]
    have side : k+(l-k) ≠ 4 := by rw [show k+(l-k)=l by ring]; exact hit
    have e := path_next z s k (l-k) (t-s) nz side
    rw [show s+(t-s)=t by ring,show k+(l-k)=l by ring] at e
    exact e

/-- The exponent for the diagonal change of modes, zero when the first frequency vanishes. -/
def payment (z : Params) (u : F) (a w : Axis) : F :=
  if w.1=0 then 0 else
    -(u*pathCost z a.1 a.2 (u⁻¹*w.1) (departure a.1 a.2 (u⁻¹*w.2)))

theorem payment_step (z : Params) (u : F) (hu : u ≠ 0) (a c : Axis) :
    payment z u a (outFreq u a c) + -(u*cross (small z) a c) =
      payment z u c (inFreq u a c) := by
  rcases a with ⟨s,k⟩
  rcases c with ⟨t,l⟩
  by_cases same : l=k
  · subst l
    simp [payment,inFreq,outFreq,cross]
  have np := mul_ne_zero hu (sub_ne_zero.mpr same)
  have cancel (d : F) : u⁻¹*(u*d)=d := by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  simp only [payment,inFreq,outFreq,ite_eq_right np,cancel,leave]
  rw [← path_cross z s k t l same]
  ring

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
