module

public import Cyc22EraseSegreDegreeAvoid

public section

/- Positive unnormalized Fourier rows and all 44 labelled cuts.
   The balanced sign is the simultaneous negative of the chart weight. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Cyc22.LengthInterface.Nonresonant
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

theorem frequency_form (q : ℂ) (U : G → R) (j : G) :
    forms q U (.inr j) = fwd q U j := by
  unfold forms
  dsimp only [Sum.elim]
  simp only [fwd,Algebra.smul_def,original_entry]

theorem derivative_form (q t : ℂ) (z : Mark → R) (i : G) (off : i ≠ 0) :
    differential q (scale (weights t) z) i =
      (1+algebraMap ℂ R t) * z (.inl i) - dual q (fun j => z (.inr j)) i := by
  have a : weights t (.inl i) = 1+t := by
    change 1+t - (if i = 0 then 22*t else 0) = _
    rw [ite_eq_right off,sub_zero]
  have b (j : G) : weights t (.inr j) = -1 := rfl
  rw [original_derivative]
  simp only [dual,a,b,Algebra.smul_def,map_add,map_one,map_neg,neg_mul,one_mul,
    mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

theorem graph_rows {U V W : G → R}
    (h : PencilRows q (algebraMap ℂ R t) U V W) :
    Weighted q (weights t) U (Sum.elim V W) := by
  refine ⟨h.gauge,?_,?_⟩
  · rintro (i | j)
    · exact h.time i
    · rw [frequency_form]
      exact h.freq j
  · intro i hi
    rw [derivative_form q t _ i hi]
    exact sub_eq_zero.mpr (h.diff ⟨i,hi⟩)

theorem chart_rows {U : G → R} {z : Mark → R}
    (h : Weighted q (weights t) U z) :
    PencilRows q (algebraMap ℂ R t) U (fun i => z (.inl i)) (fun j => z (.inr j)) := by
  refine ⟨h.anchor,fun i => h.inv (.inl i),?_,?_⟩
  · intro j
    rw [← frequency_form]
    exact h.inv (.inr j)
  · intro i
    have eq := h.deriv i.val i.property
    rw [derivative_form q t z i.val i.property] at eq
    exact sub_eq_zero.mp eq

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
