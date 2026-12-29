module

public import RFT41C14SafeCombine

public section

/- Elementary coefficient extraction by eliminating one actual
   coordinate at a time. No choice of an ambient dual basis is needed. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)}

omit [Fintype ι] in
private theorem peel (T : Finset ι) (i : ι) (f : V →ₗ[ℂ] ℂ)
    (kill : ∀ v : V, (∀ j ∈ insert i T, v.val j = 0) → f v = 0) :
    ∃ a : ℂ, ∀ v : V, (∀ j ∈ T, v.val j = 0) → f v = a * v.val i := by
  by_cases live : ∃ u : V, u.val i ≠ 0 ∧ ∀ j ∈ T, u.val j = 0
  · obtain ⟨u,hu,hT⟩ := live
    let b : V := (u.val i)⁻¹ • u
    have one : b.val i = 1 := inv_mul_cancel₀ hu
    refine ⟨f b,?_⟩
    intro v hv
    have z : f (v - v.val i • b) = 0 := by
      apply kill
      intro j hj
      change v.val j - v.val i * b.val j = 0
      rcases Finset.mem_insert.mp hj with eq | mem
      · subst j
        rw [one,mul_one,sub_self]
      · have bz : b.val j = 0 := by
          change (u.val i)⁻¹ * u.val j = 0
          rw [hT j mem,mul_zero]
        rw [hv j mem,bz,mul_zero,sub_zero]
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero,mul_comm] at z
  · refine ⟨0,?_⟩
    intro v hv
    rw [zero_mul]
    apply kill
    intro j hj
    rcases Finset.mem_insert.mp hj with eq | mem
    · subst j
      exact Classical.byContradiction fun nz => live ⟨v,nz,hv⟩
    · exact hv j mem

theorem factors (T : Finset ι) (f : V →ₗ[ℂ] ℂ)
    (kill : ∀ v : V, (∀ j ∈ T, v.val j = 0) → f v = 0) :
    ∃ c : ι → ℂ, (∀ j ∉ T, c j = 0) ∧ ∀ v : V, f v = ∑ j, c j * v.val j := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0,fun _ _ => rfl,?_⟩
    intro v
    simp [kill v (fun _ h => by simp at h)]
  | @insert i T _ ih =>
    obtain ⟨a,ha⟩ := peel T i f kill
    let g : V →ₗ[ℂ] ℂ := f - a • ((LinearMap.proj i).comp V.subtype)
    have k (v : V) (hv : ∀ j ∈ T, v.val j = 0) : g v = 0 :=
      sub_eq_zero.mpr (ha v hv)
    obtain ⟨c,hc,hf⟩ := ih g k
    refine ⟨fun j => c j + a * spike i j,?_,?_⟩
    · intro j hj
      have n : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
      have z := hc j (fun m => hj (Finset.mem_insert.mpr (Or.inr m)))
      simp [spike,Cap.pulse,n,z]
    · intro v
      have step : f v - a * v.val i = ∑ j, c j * v.val j := hf v
      have one : (∑ j, spike i j * v.val j) = v.val i := Interval.spike_value i v.val
      simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,one]
      exact sub_eq_iff_eq_add.mp step

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
