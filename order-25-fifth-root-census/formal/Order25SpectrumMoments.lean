module

public import Order25SpectrumBills
import Mathlib.Algebra.Field.ZMod

public section

/- Six mixed probes with nonzero direction coordinates recover all six forbidden
   high coefficients, without assuming a normalized offset or dropping a fibre. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General.UniformCase (bill moment moments poly exact_bill)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- All six moments of the phase against monomials of total degree at most two vanish. -/
structure EmptySix (T : PhaseTable) : Prop where
  one : moment T (fun _ _ => 1)=0
  row : moment T (fun s _ => s)=0
  col : moment T (fun _ k => k)=0
  cross : moment T (fun s k => s*k)=0
  rowSq : moment T (fun s _ => s^2)=0
  colSq : moment T (fun _ k => k^2)=0

theorem detect {T : PhaseTable} (z : ∀ a p, bill T a p = 0) : EmptySix T := by
  let m := moments T
  have read (a c h : F) (nc : c ≠ 0) (nh : h ≠ 0) : poly m a c h=0 := by
    have e : 2*(c*h)^2 * poly m a c h=0 :=
      (exact_bill T a c ⟨h,nh⟩).symm.trans (z _ _)
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (by decide : (2:F) ≠ 0) (pow_ne_zero _ (mul_ne_zero nc nh)))
  have base (a c : F) (nc : c ≠ 0) : poly m a c 1=0 := read a c 1 nc one_ne_zero
  have t : m.total=0 := by
    have d : 3*m.total=0 := by
      calc
        _ = poly m 0 1 2 - poly m 0 1 1 := by unfold poly; ring
        _ = 0 := by rw [read 0 1 2 one_ne_zero (by decide),base 0 1 one_ne_zero,sub_self]
    exact (mul_eq_zero.mp d).resolve_left (by decide)
  have q (c : F) (nc : c ≠ 0) : m.axis*c^2+m.vert*c+m.bias = 0 := by
    calc
      _ = poly m 0 c 1 := by rw [poly,t]; ring
      _ = 0 := base _ _ nc
  have split : ∀ a b u : F, a*1^2+b*1+u=0 → a*2^2+b*2+u=0 →
      a*3^2+b*3+u=0 → a=0 ∧ b=0 ∧ u=0 := by decide
  obtain ⟨axis,vert,bias⟩ := split _ _ _ (q 1 one_ne_zero) (q 2 (by decide)) (q 3 (by decide))
  have l (c : F) (nc : c ≠ 0) : m.horiz+m.skew*c=0 := by
    calc
      _ = poly m 1 c 1 := by rw [poly,t,axis,vert,bias]; ring
      _ = 0 := base _ _ nc
  obtain ⟨hor,sk⟩ := (show ∀ a b : F, a+b*1=0 → a+b*2=0 → a=0 ∧ b=0 by decide)
    _ _ (l 1 one_ne_zero) (l 2 (by decide))
  have scaled (f : F → F → F) (c : F) :
      c * moment T f = moment T (fun x y => c * f x y) := by
    simp only [moment,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have kill (c : F) (nc : c ≠ 0) (x : F) (e : c*x=0) : x=0 :=
    (mul_eq_zero.mp e).resolve_left nc
  refine ⟨t,?_,?_,?_,bias,axis⟩
  · apply kill (-2) (by decide)
    rw [scaled]
    simpa only [m,moments,neg_mul] using hor
  · apply kill 2 (by decide)
    rw [scaled]
    exact sk
  · apply kill (-2) (by decide)
    rw [scaled]
    simpa only [m,moments,neg_mul,mul_assoc] using vert

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
