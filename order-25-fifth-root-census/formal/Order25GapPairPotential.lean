module

public import Order25GapPairLap
import Order25GapPairPhysical
import Mathlib.Algebra.Field.ZMod

public section

/- Integrate the ordered potential from the exceptional return, with
   a separate zero key step. No clock and no axis is silently flipped. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Gauge

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Recover the row increment from a change r in the permuted coordinate of fibre k. -/
def departure (s k r : F) : F := port k (port k s+r)-s

/-- Use zero phase at first frequency zero and the line potential at every other mode. -/
def exponent (u : F) (a w : Axis) : F :=
  if w.1=0 then 0 else
    -(u*gauge a.1 a.2 (u⁻¹*w.1) (departure a.1 a.2 (u⁻¹*w.2)))

theorem leave (s t k : F) : departure s k (port k t-port k s) = t-s := by
  unfold departure
  rw [show port k s+(port k t-port k s)=port k t by ring,port_involution]

theorem enter (s t l : F) (hl : l ≠ 4) :
    departure t l (port l t-port l s) = t-s := by
  simp only [departure,port,ite_eq_right hl]
  ring

theorem enter_four (s t : F) :
    departure t 4 (port 4 t-port 4 s) = spin t (t-s) := by
  unfold departure spin
  rw [show t-(t-s)=s by ring,show port 4 t+(port 4 t-port 4 s) =
    2*port 4 t-port 4 s by ring]

theorem transport (s k t l : F) (ne : l ≠ k) :
    gauge t l (l-k) (departure t l (port l t-port l s)) -
      gauge s k (l-k) (t-s) = cost (s,k) (t,l) := by
  have nz := sub_ne_zero.mpr ne
  by_cases atFour : l=4
  · subst l
    rw [enter_four]
    have e := return_step t (t-s) (4-k) nz
    rw [show t-(t-s)=s by ring,show (4:F)-(4-k)=k by ring] at e
    exact e
  · rw [enter s t l atFour]
    have side : k+(l-k) ≠ 4 := by rw [show k+(l-k)=l by ring]; exact atFour
    have e := plain_step s k (l-k) (t-s) nz side
    rw [show s+(t-s)=t by ring,show k+(l-k)=l by ring] at e
    exact e

theorem forward (u : F) (hu : u ≠ 0) (a z : Axis) :
    exponent u z (inFreq u a z) - exponent u a (outFreq u a z) = -(u*cost a z) := by
  rcases a with ⟨s,k⟩
  rcases z with ⟨t,l⟩
  by_cases same : l=k
  · subst l
    simp [exponent,inFreq,outFreq,cost]
  have np := mul_ne_zero hu (sub_ne_zero.mpr same)
  have cancel (d : F) : u⁻¹*(u*d)=d := by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  simp only [exponent,inFreq,outFreq,ite_eq_right np,cancel,leave]
  rw [← transport s k t l same]
  ring

end LegendrePairs.Order25.FifthCensus.GapPair.Gauge
end
