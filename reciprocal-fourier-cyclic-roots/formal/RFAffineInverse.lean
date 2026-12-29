module

public import RFAffineActual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)

omit [Fintype I] [DecidableEq I] in
theorem rep_read (z : E) (hn : L P.j z ≠ 0) :
    P.representative (P.readings z) = (L P.j z)⁻¹ • z := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  have hg : ((L P.j z)⁻¹ • Dual.eval ℂ E z) (L P.j) = 1 := inv_mul_cancel₀ hn
  have hx : P.x (P.readings z) =
      fun k => ((L P.j z)⁻¹ • Dual.eval ℂ E z) (P.u k) := by
    funext k
    change P.u k z / L P.j z = (L P.j z)⁻¹ * P.u k z
    rw [div_eq_mul_inv, mul_comm]
  rw [map_sub, rep_apply, hx, at_read _ _ hg, map_smul]
  exact sub_self _

omit [DecidableEq I] in
theorem original_to_root (η : I → ℂ) (ht : ∑ i, η i = 0)
    {z : E} (ho : Ordinary L z) (hc : logForm L η z = 0) :
    P.readings z ∈ P.Zeros η := by
  have h (i : I) :
      L i (P.representative (P.readings z)) * P.invs (P.readings z) i = 1 := by
    rw [rep_read _ _ (ho P.j), map_smul, smul_eq_mul]
    change (L P.j z)⁻¹ * L i z * (L P.j z / L i z) = 1
    rw [mul_assoc, mul_comm (L i z), div_mul_cancel₀ _ (ho i), inv_mul_cancel₀ (ho P.j)]
  apply (P.zero_iff η ht _).mpr
  constructor
  · intro i
    rw [← rep_apply, h]
  · rw [logarithmic _ _ _ h, rep_read _ _ (ho P.j), scale_log, hc, smul_zero]

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
