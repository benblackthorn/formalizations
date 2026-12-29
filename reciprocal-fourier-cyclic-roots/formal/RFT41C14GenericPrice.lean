module

public import RFT41C14GenericMatch

public section

/- Nonresonance is on every nonempty proper subset. This statement
   does not apply to the simultaneous −1/+1 specialization. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable (q : ℂ)

/-- Graph algebra for the joint reading space at the specified weights. -/
abbrev atlas (w : Mark → ℂ) := Coords (V q) origin w

/-- Alternating sum of codimensions of labelled row spans at length fourteen. -/
@[expose] def sum14 : ℤ :=
  ∑ J : Finset Mark, (-1 : ℤ)^J.card *
    (14 - (Module.finrank ℂ (Submodule.span ℂ
      ((literal14 q) '' (↑J : Set Mark))) : ℤ))

theorem signed_read :
    Cap.signed 14 (Cap.rowRank (L q)) ∅ Finset.univ = -sum14 q := by
  have all : (Finset.univ : Finset Mark).powerset = Finset.univ := by
    ext J
    simp
  have size : Cap.dim (Cap.rowRank (L q)) ∅ Finset.univ = 14 := by
    rw [Cap.dim,Finset.empty_union,top_rank,Cap.row_empty,Nat.sub_zero,ZMod.card]
  rw [Cap.signed,size,show (-1 : ℤ)^(14 + 1 : ℕ) = -1 by norm_num,
    neg_one_mul,Cap.raw,all]
  simp only [Finset.empty_union]; rfl

theorem finite_at {w : Mark → ℂ} (ok : Admissible w) :
    Module.Finite ℂ (atlas q w) := by
  refine coords_finite (e:=tone) ⟨off_anchor,no_coloop q,no_loop q,?_⟩
  intro H hit away _
  have proper : H ≠ Finset.univ := fun eq => away (eq.symm ▸ Finset.mem_univ _)
  exact ⟨_,inv_mul_cancel₀ (ok.2 H hit proper)⟩

theorem generic_degree {w : Mark → ℂ} (ok : Admissible w) :
    Module.Finite ℂ (atlas q w) ∧ (Module.finrank ℂ (atlas q w) : ℤ) = -sum14 q :=
  ⟨finite_at q ok,(Interval.comparison 14 (rank_law q) (original_match q)
    ok origin).trans (signed_read q)⟩

/-- Balanced weight one away from the origin with the total subtracted there. -/
@[expose] def witness (i : Mark) : ℂ := 1 - (if i = origin then (Fintype.card Mark : ℂ) else 0)

theorem admissible_witness : Admissible witness := by
  apply check_away origin
  · simp [witness,Finset.sum_sub_distrib]
  · intro H hit away
    have unit (i : Mark) (hi : i ∈ H) : witness i = 1 := by
      have ne : i ≠ origin := fun h => away (h ▸ hi)
      rw [witness,ite_eq_right ne,sub_zero]
    rw [Finset.sum_congr rfl unit,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hit))

end RF.T41.Fourteen.PhysicalLength.Nonresonant
