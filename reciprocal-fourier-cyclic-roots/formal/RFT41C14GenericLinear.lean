module

public import RFT41C14GenericAxes

public section

/- Bilinear dual, not a Hermitian adjoint. Every row is an equality
   in the receiving algebra; no inference from the scalar zero set. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable (q : ℂ)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem dual_read (i : Key) (d : Mark → R) :
    (∑ s, embed q (Cap.pulse Key i) s • d s) = differential q d i := by
  rw [Fintype.sum_sum_type]
  change (∑ k : Key, Cap.pulse Key i k • d (.inl k)) +
    (∑ j : Key, embed q (Cap.pulse Key i) (.inr j) • d (.inr j)) = _
  rw [Finset.sum_eq_single_of_mem (f:=fun k => Cap.pulse Key i k • d (.inl k))
    i (Finset.mem_univ _) (fun k _ h => by simp [Cap.pulse,h])]
  have a : Cap.pulse Key i i = 1 := by simp [Cap.pulse]
  simp only [a,one_smul,pulse_at]; rfl

theorem linear_iff (u d : Mark → R) :
    LinearRows (V q) u d ↔ forms q (readTime u) = u ∧ ∀ i, differential q d i = 0 := by
  constructor
  · intro h
    constructor
    · funext s
      cases s with
      | inl i => rfl
      | inr j =>
        have a := h.left _ (row_off q j)
        rw [row_read,sub_eq_zero] at a
        exact a.symm
    · intro i
      rw [← dual_read]
      exact h.right ⟨_,member q (Cap.pulse Key i)⟩
  · rintro ⟨hu,hd⟩
    constructor
    · intro c hc
      have h (s : Mark) := (congrFun hu s).symm.trans (expand q _ s)
      simp only [h,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      have z : (∑ s, c s * embed q (Cap.pulse Key i) s) = 0 :=
        hc ⟨_,member q (Cap.pulse Key i)⟩
      rw [← Finset.sum_smul,z,zero_smul]
    · intro v
      obtain ⟨p,hp⟩ := v.property
      rw [← hp,← forms_scalar]
      have h (s : Mark) : forms q p s =
          ∑ i : Key, p i * embed q (Cap.pulse Key i) s := by
        rw [expand]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [h,Finset.sum_smul,← smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.smul_sum,dual_read,hd,smul_zero]

end RF.T41.Fourteen.PhysicalLength.Nonresonant
