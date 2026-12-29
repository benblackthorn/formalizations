module

public import Order25GapPairStripGram
import Order25LinesEntries

public section

/- With the positive Fourier convention, an offset multiplies each zero-offset fibre by one
scalar. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_sub tone_add tone_zero tone_unit)
open scoped ComplexConjugate

/-- The alternating sum of the four centered phase values on the given rectangle. -/
@[expose]
def cross (d : Sheet) (a c : Axis) : F :=
  (place d c - place d (a.1,c.2)) - (place d (c.1,a.2) - place d a)

/-- Weighted Fourier equations for the centered phase at exponent multiplier w. -/
@[expose]
def Visible (d : Sheet) (w : F) (x : Modes) : Prop :=
  ∀ a c : Axis, x a (outFreq w a c) = tone (-(w*cross d a c)) * x c (inFreq w a c)

theorem factor (d : Sheet) (w : F) (a z c b : Axis) :
    rectangle (raw d w) (leftSite a z) (rightSite a z) (leftSite c b) (rightSite c b) =
      tone (-(w*cross d a c)) *
      rectangle (board false w) (leftSite a z) (rightSite a z) (leftSite c b) (rightSite c b) := by
  have ratio (r s t u : F) : tone r * tone s * conj (tone t * tone u) =
      tone (r+s-(t+u)) := by rw [tone_sub,tone_add,tone_add]
  have zero (i l : Axis) : board false w i l =
      tone (w*(i.2*l.1+l.2*port l.1 i.1)) := by
    change tone (w*(i.2*l.1+l.2*port l.1 i.1+0*offset i.1 l.1)) = _
    rw [zero_mul,add_zero]
  simp only [rectangle,raw_entry,zero,ratio]
  rw [← mul_div_assoc,← tone_add]
  apply congrArg (fun v : F => tone v / 25)
  simp only [leftSite,rightSite,cross]
  ring

theorem raw_fiber (d : Sheet) (w : F) (x : Modes) (a z c : Axis) :
    fibre (raw d w) (unpack x) a z c =
      tone (dot (outFreq w a c) z) * (tone (-(w*cross d a c)) * x c (inFreq w a c)) := by
  calc
    _ = tone (-(w*cross d a c)) * fibre (board false w) (unpack x) a z c := by
      unfold fibre
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [factor,mul_assoc]
    _ = _ := by
      rw [fibre_read,show tilt false = 0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero,one_mul]
      ring

/-- The weighted pullback on modes with phase given by the centered rectangle difference. -/
@[expose]
def pull (d : Sheet) (w : F) (x : Modes) : Modes := fun a p =>
  let c := dest w a p
  tone (-(w*cross d a c)) * x c (inFreq w a c)

theorem on_input (d : Sheet) (w : F) (hw : w ≠ 0) (x : Modes) :
    actOn (raw d w) (unpack x) = unpack (pull d w x) := by
  apply Matrix.ext
  rintro ⟨s,z⟩ ⟨k,y⟩
  let a : Axis := (s,k)
  let t : Axis := (z,y)
  let f := fun p => tone (dot p t) * pull d w x a p
  change actOn (raw d w) (unpack x) (leftSite a t) (rightSite a t) = ∑ p, f p
  rw [regroup,← Equiv.sum_comp (frequency w hw a) f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [raw_fiber]
  change _ = tone (dot (outFreq w a c) t) * pull d w x a (outFreq w a c)
  simp only [pull,dest_out w hw]

theorem visible_iff (d : Sheet) (w : F) (hw : w ≠ 0) (x : Modes) :
    Visible d w x ↔ pull d w x = x := by
  constructor
  · intro e
    funext a p
    have h := e a (dest w a p)
    rw [out_dest w hw] at h
    exact h.symm
  · intro e a c
    have h := congrFun (congrFun e a) (outFreq w a c)
    simp only [pull,dest_out w hw] at h
    exact h.symm

theorem fixed_iff (d : Sheet) (w : F) (hw : w ≠ 0) (X : V) :
    actOn (raw d w) X = X ↔ Visible d w (pack X) := by
  have e := on_input d w hw (pack X)
  rw [unpack_pack] at e
  rw [visible_iff d w hw,e]
  constructor
  · intro h
    have k := congrArg pack h
    rw [pack_unpack] at k
    exact k
  · intro h
    rw [h,unpack_pack]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
