module

public import Cyc22EraseDegreeRankInterface
public import RFT21IntervalInductionInterface
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum

public section

/- Nonresonance is on every nonempty proper subset. This statement
   does not apply to the simultaneous −1/+1 specialization. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable (q : ℂ)

/-- Weighted coordinate algebra of the embedded Fourier arrangement. -/
abbrev atlas (w : Mark → ℂ) := Coords (V q) origin w

/-- Alternating sum of codimensions of spans of the selected arrangement forms. -/
@[expose] def sum22 : ℤ :=
  ∑ J : Finset Mark, (-1 : ℤ)^J.card *
    (22 - (Module.finrank ℂ (Submodule.span ℂ
      ((L q) '' (↑J : Set Mark))) : ℤ))

theorem signed_read :
    Cap.signed 22 (Cap.rowRank (L q)) ∅ Finset.univ = -sum22 q := by
  have all : (Finset.univ : Finset Mark).powerset = Finset.univ := by
    ext J
    simp
  have size : Cap.dim (Cap.rowRank (L q)) ∅ Finset.univ = 22 := by
    rw [Cap.dim,Finset.empty_union,top_rank,Cap.row_empty,Nat.sub_zero]
    exact ZMod.card 22
  rw [Cap.signed,size,show (-1 : ℤ)^(22 + 1 : ℕ) = -1 by norm_num,
    neg_one_mul,Cap.raw,all]
  simp only [Finset.empty_union]; rfl

theorem finite_at {w : Mark → ℂ} (ok : Admissible w) :
    Module.Finite ℂ (atlas q w) := by
  refine coords_finite (e:=tone) ⟨off_anchor,no_coloop q,no_loop q,?_⟩
  intro H hit away _
  have proper : H ≠ Finset.univ := fun eq => away (eq.symm ▸ Finset.mem_univ _)
  exact ⟨_,inv_mul_cancel₀ (ok.2 H hit proper)⟩

theorem generic_degree {w : Mark → ℂ} (ok : Admissible w) :
    Module.Finite ℂ (atlas q w) ∧ (Module.finrank ℂ (atlas q w) : ℤ) = -sum22 q :=
  ⟨finite_at q ok,(Interval.comparison 22 (rank_law q) (original_match q)
    ok origin).trans (signed_read q)⟩

end Cyc22.LengthInterface.Nonresonant
end
