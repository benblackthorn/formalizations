module

public import RFT21ResidualCutInterface

public section

/- Move a row to the last position without changing the full ideal.
   This is an equality of generated ideals, not a zero-set test. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Residual
open Koszul
open scoped BigOperators Classical

variable {R : Type} [CommRing R]

theorem congr_last {I : Ideal R} {g h : R} (diff : g-h ∈ I) :
    enlarge I g = enlarge I h := by
  apply le_antisymm
  · apply bound_last (within I h)
    have f := (enlarge I h).add_mem (within I h diff) (extra I h)
    rwa [sub_add_cancel] at f
  · apply bound_last (within I g)
    have f := (enlarge I g).sub_mem (extra I g) (within I g diff)
    rwa [sub_sub_cancel] at f

variable {τ : Type} [DecidableEq τ]

/-- Family with just the distinguished row replaced. -/
@[expose] def swapRow (f : τ → R) (e : τ) (g : R) (i : τ) := if i = e then g else f i
/-- Ideal spanned by the given row family. -/
abbrev rows (f : τ → R) := Ideal.span (Set.range f)

omit [DecidableEq τ] in
theorem hit (f : τ → R) (i : τ) : f i ∈ rows f := Ideal.subset_span ⟨i,rfl⟩

omit [DecidableEq τ] in
theorem bound_rows (f : τ → R) {J : Ideal R} (h : ∀ i, f i ∈ J) : rows f ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

theorem swapped (f : τ → R) (e : τ) (g : R) :
    enlarge (rows (swapRow f e g)) (f e) = enlarge (rows f) g := by
  have hg : g ∈ rows (swapRow f e g) := by
    simpa [swapRow] using hit (swapRow f e g) e
  apply le_antisymm
  · refine bound_last (bound_rows _ ?_) (within _ _ (hit f e))
    intro i
    by_cases v : i = e
    · rw [swapRow,ite_eq_left v]
      exact extra _ _
    · rw [swapRow,ite_eq_right v]
      exact within _ _ (hit f i)
  · refine bound_last (bound_rows _ ?_) (within _ _ hg)
    intro i
    by_cases v : i = e
    · rw [v]
      exact extra _ _
    · refine within (rows (swapRow f e g)) (f e) ?_
      simpa only [swapRow,ite_eq_right v] using hit (swapRow f e g) i

end Residual
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
