module

public import RFSVTubeDomain
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

variable {A ι : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [Fintype ι]

/-- Apply isolation to a domain quotient of the very same affine presentation.
The input does not demand that the fibre or its marked point be reduced. -/
theorem isolated_prime (χ₀ : A →ₐ[ℂ] ℂ) (x : ι → A) (O : Set (ι → ℂ)) (ho : IsOpen O)
    (hp : (fun i => χ₀ (x i)) ∈ O) (t : A)
    (hi : ∀ χ : A →ₐ[ℂ] ℂ, χ t = 0 → (fun i => χ (x i)) ∈ O → χ = χ₀)
    (P : Ideal A) [P.IsPrime] (ht : t ∈ P) (hle : P ≤ RingHom.ker χ₀.toRingHom) :
    P = RingHom.ker χ₀.toRingHom := by
  let ψ₀ := Ideal.Quotient.liftₐ P χ₀ (fun _ h => RingHom.mem_ker.mp (hle h))
  let q := Ideal.Quotient.mkₐ ℂ P
  have hψ (ψ : (A ⧸ P) →ₐ[ℂ] ℂ) (h : (fun i => ψ (q (x i))) ∈ O) : ψ = ψ₀ := by
    have hq : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    have he := hi (ψ.comp q) (by rw [AlgHom.comp_apply, hq, map_zero]) h
    apply AlgHom.ext
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P a
    exact DFunLike.congr_fun he b
  have hk := isolated_domain ψ₀ (fun i => q (x i)) O ho hp hψ
  refine le_antisymm hle ?_
  intro a ha
  have hm : q a ∈ RingHom.ker ψ₀.toRingHom := ha
  rw [hk, Ideal.mem_bot] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mp hm

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
