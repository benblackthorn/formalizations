module

public import RFDeconeMovingBranch

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- A nonzero normal coefficient ensures that an exterior label can be
chosen. Its form trivializes the entire ordinary projective complement. -/
theorem outside_patch (C : Circuit I E) (u : E) (hu : u ≠ 0)
    (hp : C.common u) (a : I) (ha : a ∈ C.R)
    (v : E) (hv : C.solves v) (hk : C.normal u v ≠ 0) :
    ∃ (Q : Frame C) (j : I) (r : ℂ), j ∈ C.Rᶜ ∧ Q.u = u ∧ Q.a = a ∧
      Q.v = v + r • u ∧ C.normal Q.u Q.v = C.normal u v ∧
      Q.α = (C.ell j Q.u)⁻¹ • C.ell j := by
  have hne : (C.Rᶜ : Finset I).Nonempty := by
    by_contra h
    apply hk
    rw [Circuit.normal, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
  obtain ⟨j, hj⟩ := hne
  have he : C.ell j u ≠ 0 := mt (C.incident hu hp j).mp (Finset.mem_compl.mp hj)
  let α := (C.ell j u)⁻¹ • C.ell j
  have hα : α u = 1 := inv_mul_cancel₀ he
  let r := -α v
  have hg : α (v + r • u) = 0 := by
    rw [map_add, map_smul, hα, smul_eq_mul, mul_one]
    exact add_neg_cancel _
  exact ⟨⟨u, hu, hp, a, ha, α, hα, v + r • u, C.solution_shift hp hv r, hg⟩,
    j, r, hj, rfl, rfl, rfl, C.normal_shift hu hp v r, rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
