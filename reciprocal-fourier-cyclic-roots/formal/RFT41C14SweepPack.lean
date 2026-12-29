module

public import RFT41C14SweepClear

public section

/- Identical ambient variables and mixed packing as in the T2.1
   recurrence. The line and paid charges now come from this Plan. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Plan
variable (D : Plan ι) {R : Type} [CommRing R] [Algebra ℂ R]

/-- Inverse, linear, normalization and product requirements along the sweep. -/
structure Solution (D : Plan ι) (t : Vars ι → R) : Prop where
  door : b t * D.den (s t) = 1
  lin : LinearRows D.V (l t) (r t)
  anchor : l t D.o = 1
  pairs : ∀ i, l t i * r t i = D.u (s t) i

/-- One equation of the sweep system on an assignment. -/
@[expose] def row (t : Vars ι → R) : Rules ι → R
  | .inl _ => b t * D.den (s t) - 1
  | .inr (.inl i) => mixed (packing D.V) (l t) (r t) i
  | .inr (.inr i) =>
    if i = D.o then l t D.o - 1 else l t i * r t i - D.u (s t) i

theorem system (t : Vars ι → R) : (∀ i, D.row t i = 0) ↔ Solution D t := by
  constructor
  · intro h
    have lin := (mixed_iff (packing D.V) (l t) (r t)).mp (fun i => h (.inr (.inl i)))
    refine ⟨sub_eq_zero.mp (h (.inl ())),lin,?_,?_⟩
    · have a := h (.inr (.inr D.o))
      rwa [row,ite_eq_left rfl,sub_eq_zero] at a
    · apply recover_anchor D.o lin (D.balanced (s t))
      intro i hi
      have z := h (.inr (.inr i))
      rwa [row,ite_eq_right hi,sub_eq_zero] at z
  · intro h i
    rcases i with _ | (i|i)
    · exact sub_eq_zero.mpr h.door
    · exact (mixed_iff (packing D.V) _ _).mpr h.lin i
    · by_cases p : i = D.o
      · rw [row,ite_eq_left p,h.anchor,sub_self]
      · rw [row,ite_eq_right p,h.pairs,sub_self]

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
