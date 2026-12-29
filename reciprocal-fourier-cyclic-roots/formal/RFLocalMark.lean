module

public import RFLocalRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Inverse value one on circuit labels and the reciprocal exterior value elsewhere. -/
noncomputable abbrev invAt (i : I) : ℂ :=
  if i ∈ D.R then 1 else (D.ell i P.u)⁻¹

/-- Chart point at radius zero with the reciprocal normal value in the guard slot. -/
noncomputable abbrev marked : Index I ι → ℂ :=
  Sum.elim (fun tag : Bool => if tag then (D.normal P.u P.v)⁻¹ else 0)
    (Sum.elim (fun _ => 0) (invAt P))

theorem marked_pole (i : I) :
    pole P b (0 : ℂ) 0 i * invAt P i = 1 := by
  by_cases hi : i ∈ D.R
  · simp [pole, hi, turn, invAt]
  · have h := P.outside i (Finset.mem_compl.mpr hi)
    simp [pole, hi, invAt, h]

theorem normal_at :
    normalRow P b D.w (0 : ι → ℂ) (invAt P) = D.normal P.u P.v := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn := Finset.mem_compl.mp hi
  simp [ray, turn, invAt, hn, div_eq_mul_inv, smul_eq_mul]

theorem marked_zero (hk : D.normal P.u P.v ≠ 0) :
    ∀ j, rows P b D.w (marked P) j = 0 := by
  apply (rows_iff P b D.w _).mpr
  refine ⟨?_, ?_, ?_, marked_pole P b⟩
  · change radialRow P b D.w (0 : ℂ) 0 (invAt P) = 0
    rw [radialRow, D.balance, map_zero, zero_mul, add_zero]
  · change normalRow P b D.w (0 : ι → ℂ) (invAt P) * (D.normal P.u P.v)⁻¹ = 1
    rw [normal_at, mul_inv_cancel₀ hk]
  · intro k
    change angleRow P b D.w (0 : ℂ) (invAt P) k = 0
    rw [angleRow, zero_mul, add_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) (D.row_sum (b k))
    intro i hi
    simp only [invAt, ite_eq_left hi, smul_eq_mul, mul_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
