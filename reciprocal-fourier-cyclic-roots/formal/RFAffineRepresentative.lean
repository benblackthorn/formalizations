module

public import RFAffinePolynomial

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)

/-- This formula uses the original affine gauge, not a separate root
of an auxiliary system. -/
noncomputable abbrev representative (v : P.J → ℂ) : E :=
  P.o + ∑ k, P.x v k • (P.b k : E)

omit [Fintype I] [DecidableEq I] in
theorem rep_apply (v : P.J → ℂ) (f : Dual ℂ E) :
    f (P.representative v) = P.atCoords (P.x v) f := by
  rw [representative, map_add, map_sum, at_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem rep_gauge (v : P.J → ℂ) : L P.j (P.representative v) = 1 := by
  rw [rep_apply, at_gauge]

omit [Fintype I] [DecidableEq I] in
theorem rep_coord (v : P.J → ℂ) (k : P.K) :
    P.u k (P.representative v) = v (.inl k) := by
  rw [rep_apply, at_coord]

omit [Fintype I] [DecidableEq I] in
theorem rep_ne (v : P.J → ℂ) : P.representative v ≠ 0 := by
  intro h
  have e := P.rep_gauge v
  rw [h, map_zero] at e
  exact zero_ne_one e

/-- Normalized kernel coordinates and ratios to the normalizing form. -/
noncomputable abbrev readings (z : E) : P.J → ℂ :=
  Sum.elim (fun k => P.u k z / L P.j z) (fun i => L P.j z / L i z)

omit [Fintype I] [DecidableEq I] in
theorem readings_scale (z : E) (c : ℂ) (hc : c ≠ 0) :
    P.readings (c • z) = P.readings z := by
  funext i
  rcases i with k | i <;>
    simp only [readings, Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul,
      mul_div_mul_left _ _ hc]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
