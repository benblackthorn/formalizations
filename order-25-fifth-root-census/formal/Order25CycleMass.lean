module

public import Order25CycleFixed

/-! Compute the fixed phase counts over uniform and mixed assignments on the cycles. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cycles
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical
variable {ι : Type} (T : Chart ι) (c : F)

theorem fixed_dimensions [Fintype ι] (L : ι → Line) (o : ι) :
    (Same L o → finrank F ↥(Fixed T c L) = 3 * Fintype.card ι - 3) ∧
    (¬ Same L o → finrank F ↥(Fixed T c L) = 3 * Fintype.card ι - 4) := by
  rw [← (comparison T c L).finrank_eq]
  exact values L o

/-- Sum the fixed phase counts over uniform and mixed assignments of directions to the cycles.
-/
@[expose]
def mass [Fintype ι] [DecidableEq ι] (o : ι) : ℕ :=
    (∑ l : Uniform o, (5:ℕ) ^ finrank F ↥(Fixed T c l.val)) +
    (∑ l : Mixed o, (5:ℕ) ^ finrank F ↥(Fixed T c l.val))

theorem mass_eq [Fintype ι] [DecidableEq ι] (o : ι) :
    mass T c o = 6 * 5^(3 * Fintype.card ι - 3) +
      (6^Fintype.card ι - 6) * 5^(3 * Fintype.card ι - 4) := by
  have a (l : Uniform o) : finrank F ↥(Fixed T c l.val) = 3 * Fintype.card ι - 3 :=
    (fixed_dimensions T c l.val o).1 l.property
  have b (l : Mixed o) : finrank F ↥(Fixed T c l.val) = 3 * Fintype.card ι - 4 :=
    (fixed_dimensions T c l.val o).2 l.property
  obtain ⟨u,m⟩ := counts o
  simp only [mass,a,b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,u,m]

theorem original_keys (e : F) :
    ((∀ k : F, step half (centre half e) k = 4*k+e) ∧
      mass half (centre half e) 0 = 6*5^6 + 210*5^5) ∧
    ((∀ k : F, step double (centre double e) k = 2*k+e) ∧
      mass double (centre double e) 0 = 6*5^3 + 30*5^2) ∧
    ((∀ k : F, step triple (centre triple e) k = 3*k+e) ∧
      mass triple (centre triple e) 0 = 6*5^3 + 30*5^2) := by
  refine ⟨⟨affine half e,?_⟩,⟨affine double e,?_⟩,⟨affine triple e,?_⟩⟩
  · rw [mass_eq]; decide
  · rw [mass_eq]; decide
  · rw [mass_eq]; decide

end Order25.RowIncidence.Geometry.Cycles
