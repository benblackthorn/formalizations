module

public import BHP8CyclicTurn
public import BHP8CyclicTrack
public import BHP8JointModel

import Mathlib.Topology.Order

public section

open scoped Fin.NatCast

/- Pull back the block representation, not its Haar distribution. The
   second quarter turn and both finite signs are driven by the SAME tick. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic

/-- The quarter-turn `i` as a point of the unit circle. -/
def imaginary : Circle := ⟨Complex.I,by
  change Complex.I ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  have h : Complex.normSq Complex.I = 1 := by rw [← energy]; norm_num
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith only [h,norm_nonneg Complex.I]⟩

/-- Fourth root of unity indexed by its exponent modulo four. -/
def fourth (k : Fin 4) : Circle := imaginary ^ k.val

theorem fourth_value (k : Fin 4) : (fourth k : ℂ) = quarter k := by
  rw [fourth,Circle.coe_pow]
  change Complex.I ^ k.val = quarter k
  have a : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases a with rfl | rfl | rfl | rfl
  · exact pow_zero _
  · exact pow_one _
  · change Complex.I ^ 2 = -1
    rw [pow_two,Complex.I_mul_I]
  · change Complex.I ^ 3 = -Complex.I
    rw [pow_succ,pow_two,Complex.I_mul_I,neg_one_mul]

theorem fourth_zero : fourth 0 = 1 := pow_zero _

theorem fourth_add (k l : Fin 4) : fourth (k+l) = fourth k * fourth l := by
  have a : imaginary ^ 4 = 1 := by
    apply Circle.coe_injective
    rw [Circle.coe_pow,Circle.coe_one]
    change Complex.I ^ 4 = 1
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_two Complex.I,Complex.I_mul_I]
    norm_num
  have wrap : ∀ i j : Fin 4, i.val+j.val=(i+j).val ∨
      i.val+j.val=(i+j).val+4 := by decide
  unfold fourth
  rw [← pow_add]
  rcases wrap k l with p | p
  · rw [p]
  · rw [p,pow_add,a,mul_one]

variable {q : ℕ} [NeZero q] (h : 4 ∣ q)

theorem label_one : label h 1 = 1 := by
  have b := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h
  have e : (1 : Fin q).val = 1 := by
    simpa only [Nat.cast_one] using
      (Fin.val_natCast 1 q).trans (Nat.mod_eq_of_lt (by omega))
  apply Fin.ext
  change (1 : Fin q).val % 4 = (1 : Fin 4).val
  rw [e]; rfl

/-- Embed the circle and its cyclic label in the two-rotation model. -/
@[expose] def intoJoint : Track Circle q →* Joint.Space q where
  toFun x := ((spin x.1,spin (fourth (label h x.2.toAdd))),x.2)
  map_one' := by
    change ((spin 1,spin (fourth (label h 0))),(1 : Multiplicative (Fin q))) = ((1,1),1)
    rw [map_zero,fourth_zero,spin_one]
  map_mul' x y := by
    refine Prod.ext (Prod.ext (spin_mul x.1 y.1) ?_) rfl
    change spin (fourth (label h (x.2.toAdd+y.2.toAdd))) =
      spin (fourth (label h x.2.toAdd)) * spin (fourth (label h y.2.toAdd))
    rw [map_add,fourth_add,spin_mul]

theorem into_cont : Continuous (intoJoint h) := by
  have m : Continuous (fun t : Multiplicative (Fin q) => spin (fourth (label h t.toAdd))) :=
    continuous_of_discreteTopology
  exact ((spin_cont.comp continuous_fst).prodMk (m.comp continuous_snd)).prodMk continuous_snd

end Butson.EightMoment.PeakBridge.Cyclic
