module

public import Cyc22L198Chart
public import Cyc22ProductChart
public import Mathlib.Data.Fintype.BigOperators

public section

/- The physical decone drops one *weight*, not one inverse slot.
   Both sides use the same polynomial ring on 22+22+22 variables. -/
namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface (Off chartRel Critical)
noncomputable section

/-- Weight function restricted to the marks of the deconed chart. -/
@[expose] def restrictWeight (w : Weight) : Cyc22.LengthInterface.Weight ℂ :=
  Sum.elim (fun i : Off => w (.inl i.val)) (fun j : G => w (.inr j))

theorem restrict_center : restrictWeight central = Cyc22.LengthInterface.central := rfl

theorem coordinate (a : G) : chartForm (.inl a) = xVar a := by
  unfold chartForm
  rw [Finset.sum_eq_single a]
  · simp [coefficient]
  · intro i _ hi
    simp [coefficient, Ne.symm hi]
  · simp

theorem inverse_time (w : Weight) (i : G) :
    chartRel zeta (restrictWeight w) (.inr (.inl i)) =
      chartForm (.inl i) * inverseVar (.inl i) - 1 := by
  rw [coordinate]; rfl

theorem inverse_frequency (w : Weight) (j : G) :
    chartRel zeta (restrictWeight w) (.inr (.inr (.inl j))) =
      chartForm (.inr j) * inverseVar (.inr j) - 1 := rfl

theorem off_direction (w : Weight) (i : Off) :
    chartRel zeta (restrictWeight w) (.inr (.inr (.inr i))) =
      logarithmic w i.val := by
  have time :
      (∑ a : G, MvPolynomial.C (w (.inl a) * coefficient (.inl a) i.val) *
        inverseVar (.inl a)) =
      MvPolynomial.C (w (.inl i.val)) * inverseVar (.inl i.val) := by
    rw [Finset.sum_eq_single i.val]
    · simp [coefficient]
    · intro a _ ha
      simp [coefficient, ha]
    · simp
  unfold logarithmic
  rw [Fintype.sum_sum_type, time]; rfl

theorem chart_range (w : Weight) :
    chartRows w = Set.range (chartRel zeta (restrictWeight w)) := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    rcases hp with h | ⟨m, h⟩ | ⟨i, hi, h⟩
    · exact ⟨.inl (), h.symm⟩
    · cases m with
      | inl a => exact ⟨.inr (.inl a), (inverse_time w a).trans h.symm⟩
      | inr j => exact ⟨.inr (.inr (.inl j)), (inverse_frequency w j).trans h.symm⟩
    · exact ⟨.inr (.inr (.inr ⟨i, hi⟩)), (off_direction w ⟨i, hi⟩).trans h.symm⟩
  rintro ⟨r, rfl⟩
  rcases r with u | i | j | k
  · cases u
    exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨.inl i, inverse_time w i⟩)
  · exact Or.inr (Or.inl ⟨.inr j, inverse_frequency w j⟩)
  · exact Or.inr (Or.inr ⟨k.val, k.property, off_direction w k⟩)

theorem exact_ideal (w : Weight) :
    criticalIdeal w = Ideal.span (Set.range (chartRel zeta (restrictWeight w))) := by
  rw [← chart_span, chart_range]

end
end RF.CyclicRootRoles.At22.CompareAtlas
