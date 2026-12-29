module

public import RFT41C14SafeLetter

public section

/- The heavy and opposite-light substitutions have different
   directions. For the latter use w_j at the LIGHT coordinate j. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Exponents
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
variable {V : Submodule ℂ (ι → ℂ)} {o : ι} {w : ι → A} {x d : ι → R}

theorem transfer (ok : Safe V w) (lin : LinearRows V x d)
    (rows : ∀ i, x i * d i = algebraMap A R (w i))
    (W : Submodule A R) (M : R) (H : Finset ι)
    (hn : H.Nonempty) (hp : H ≠ Finset.univ) (a : ι → R)
    (split : ∀ i ∈ H, M = a i * x i)
    (move : ∀ i ∈ H, ∀ j ∉ H, a i * x j ∈ W) : M ∈ W := by
  have swap (i : ι) (hi : i ∈ H) (j : ι) (hj : j ∉ H) : M * d i * x j ∈ W := by
    have h := W.smul_mem (w i) (move i hi j hj)
    rw [Algebra.smul_def,← rows i] at h
    have eq : M * d i * x j = x i * d i * (a i * x j) := by
      rw [split i hi]
      ring
    rw [eq]
    exact h
  rcases ok.split H hn hp with unit | blocked
  · exact heavy_step x d w rows (fun P => projected lin P LinearMap.id) W M H swap unit
  · by_cases live : Full V H
    · obtain ⟨j,hj,c,hc,rel⟩ := letter (H:=Hᶜ) (flip lin) (fun hd => blocked ⟨live,hd⟩)
      have jlight := Finset.mem_compl.mp hj
      have sum : M * d j * x j ∈ W := by
        rw [rel,Finset.mul_sum,Finset.sum_mul]
        apply W.sum_mem
        intro i _
        by_cases hi : i ∈ H
        · rw [mul_smul_comm,smul_mul_assoc]
          exact (W.restrictScalars ℂ).smul_mem _ (swap i hi j jlight)
        · rw [hc i (Finset.mem_compl.mpr hi),zero_smul,mul_zero,zero_mul]
          exact W.zero_mem
      have charge : w j • M ∈ W := by
        rw [Algebra.smul_def,← rows j,mul_comm (x j),mul_comm _ M,← mul_assoc]
        exact sum
      obtain ⟨b,hb⟩ := ok.single j
      have m := W.smul_mem b charge
      rwa [smul_smul,hb,one_smul] at m
    · obtain ⟨i,hi,c,hc,rel⟩ := letter lin live
      rw [split i hi,rel,Finset.mul_sum]
      apply W.sum_mem
      intro j _
      by_cases hj : j ∈ H
      · rw [hc j hj,zero_smul,mul_zero]
        exact W.zero_mem
      · rw [mul_smul_comm]
        exact (W.restrictScalars ℂ).smul_mem _ (move i hi j hj)

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
