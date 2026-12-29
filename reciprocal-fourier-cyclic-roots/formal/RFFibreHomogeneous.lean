module

public import RFFibreProjection

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

include ht hr in
theorem ambient_lift (p : P.Zeros η) :
    ambientPoint A (chart A η (P.representative p.val)) =
      (A.P.α (P.representative p.val))⁻¹ • P.representative p.val := by
  rw [← compare_lift A P η ht hr p]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro g
  rw [map_sub, ambient_original A η ht _ g (support A η hr), compare_read,
    Equiv.apply_symm_apply, data_z, Gauge.complex, original_representative,
    original_representative, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm, sub_self]

include ht hr in
theorem in_region (p : P.Zeros η) {U : Set E}
    (hs : ∀ x (c : ℂ), c ≠ 0 → (c • x ∈ U ↔ x ∈ U)) :
    ambientPoint A (chart A η (P.representative p.val)) ∈ U ↔
      P.representative p.val ∈ U := by
  rw [ambient_lift A P η ht hr]
  exact hs _ _ (inv_ne_zero ((exterior A).regular (P.root_to_original η ht p.property).1))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
