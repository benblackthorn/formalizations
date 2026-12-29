module

public import Cyc22ErasePatchRows
public import Cyc22EraseSupportPair

public section

/- The Choice fixes gauges and the deformation ONLY. The zero masks
   are computed from an arbitrary special evaluation. Neither a Site
   nor coincidence with the k in the chart parameter is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {c : Choice q k h w}

/-- Identity map on the saturated patch algebra. -/
abbrev ident (c : Choice q k h w) := AlgHom.id ℂ (After c)

/-- Time and frequency weights with their respective perturbations. -/
@[expose] def weights (c : Choice q k h w) : Label → After c
  | .inl i => 1 + base c * algebraMap ℂ _ (c.μ i)
  | .inr j => -1 + base c * algebraMap ℂ _ (c.ν j)

theorem d_eq (c : Choice q k h w) (i : G) :
    rd (ident c) i = opposite q (ru (ident c)) (.inl i) := by
  rw [opposite]
  calc
    _ = rd (ident c) i + dual q (ru (ident c)) i - dual q (ru (ident c)) i := by ring
    _ = _ := by rw [opposite_row,zero_sub]

theorem complete (c : Choice q k h w) (e : Label) :
    primal q (rx (ident c)) e * opposite q (ru (ident c)) e = radial c * weights c e := by
  rcases e with i | j
  · rw [← d_eq]
    exact own_row (ident c) i
  · exact other_row (ident c) j

/-- Evaluation on the saturated patch through specialization at the base parameter. -/
abbrev observe (p : special c →ₐ[ℂ] ℂ) := p.comp (specialize (base c))
/-- Observed value of a position coordinate at the marked point. -/
abbrev primalAt (p : special c →ₐ[ℂ] ℂ) (i : G) := observe p (rx (ident c) i)
/-- Observed value of a frequency dependence coordinate. -/
abbrev dualAt (p : special c →ₐ[ℂ] ℂ) (j : G) := observe p (ru (ident c) j)

theorem weight_at (p : special c →ₐ[ℂ] ℂ) (e : Label) :
    observe p (weights c e) = cost e := by
  have zero : observe p (base c) = 0 := by
    change p (specialize (base c) (base c)) = 0
    rw [parameter_zero,map_zero]
  rcases e with i | j <;>
    simp only [weights,cost,map_add,map_mul,map_one,map_neg,zero,zero_mul,add_zero]

theorem boundary (p : special c →ₐ[ℂ] ℂ)
    (at_zero : p (specialize (base c) (radial c)) = 0) :
    Law (primal q) (primalAt p) ∧ Law (opposite q) (dualAt p) ∧
    (∀ e, primal q (primalAt p) e * opposite q (dualAt p) e = 0) ∧
    primal q (primalAt p) (.inl c.L) ≠ 0 ∧ opposite q (dualAt p) (.inl c.I) ≠ 0 ∧
    primal q (primalAt p) (.inl c.I) = 0 ∧ opposite q (dualAt p) (.inl c.L) = 0 := by
  obtain ⟨one,two⟩ := both_laws q (observe p) (radial c) (regular c)
    (rx (ident c)) (ru (ident c)) (weights c) (complete c) (weight_at p)
  have hr : observe p (radial c) = 0 := at_zero
  have disjoint (e : Label) :
      primal q (primalAt p) e * opposite q (dualAt p) e = 0 := by
    have hrow := congrArg (observe p) (complete c e)
    rw [map_mul,map_mul,primal_map,opposite_map,hr,zero_mul] at hrow
    exact hrow
  have nx : primal q (primalAt p) (.inl c.L) ≠ 0 := by
    change observe p (rx (ident c) c.L) ≠ 0
    rw [normalized,scalar_read]
    exact c.nzX
  have nd : opposite q (dualAt p) (.inl c.I) ≠ 0 := by
    change opposite q (fun j => observe p (ru (ident c) j)) (.inl c.I) ≠ 0
    rw [← opposite_map,← d_eq,normalizedD,scalar_read]
    exact c.nzD
  exact ⟨one,two,disjoint,nx,nd,(mul_eq_zero.mp (disjoint (.inl c.I))).resolve_right nd,
    (mul_eq_zero.mp (disjoint (.inl c.L))).resolve_left nx⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support
end
