module

public import RFT41OrdinaryMayer
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

universe u

theorem finite_middle {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (f : V →ₗ[ℚ] W)
    (hr : FiniteDimensional ℚ (LinearMap.range f))
    (hk : FiniteDimensional ℚ (LinearMap.ker f)) : FiniteDimensional ℚ V := by
  let := hr
  let := hk
  obtain ⟨e⟩ := quotient_prod_linearEquiv (LinearMap.ker f)
  let i := f.quotKerEquivRange.symm.prodCongr (LinearEquiv.refl ℚ (LinearMap.ker f))
  exact FiniteDimensional.of_surjective (i.trans e).toLinearMap (i.trans e).surjective

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

/-- Finiteness of every term of the union, before taking any Euler sums. -/
theorem finite_union_homology (m : Connection s t) (hs : Tame s) (ht : Tame t)
    (hi : Tame (s ∩ t : Set A)) (q : ℕ) :
    FiniteDimensional ℚ (groupQ (s ∪ t : Set A) q) := by
  cases q with
  | zero =>
    let := hs.1 0
    let := ht.1 0
    exact FiniteDimensional.of_surjective (mergeQ s t 0) m.last
  | succ q =>
    let := hs.1 (q + 1)
    let := ht.1 (q + 1)
    let := hi.1 q
    apply finite_middle (m.back q)
    · rw [m.overlap q]
      exact FiniteDimensional.of_injective (LinearMap.ker (wedgeQ s t q)).subtype
        (fun _ _ h => Subtype.ext h)
    · rw [m.whole q]
      infer_instance

/-- Previous-degree kernel dimension of the signed overlap map, zero in degree zero. -/
noncomputable abbrev incoming : ℕ → ℤ :=
  fun q => Nat.casesOn (motive := fun _ => ℤ) q 0 fun i =>
    (finrank ℚ (LinearMap.ker (wedgeQ s t i)) : ℤ)

theorem middle_rank (m : Connection s t) (hs : Tame s) (ht : Tame t)
    (hi : Tame (s ∩ t : Set A)) (q : ℕ) :
    (finrank ℚ (LinearMap.range (mergeQ s t q)) : ℤ) =
      betti s q + betti t q - betti (s ∩ t : Set A) q + incoming s t (q + 1) := by
  let := hs.1 q
  let := ht.1 q
  let := hi.1 q
  have h₁ := LinearMap.finrank_range_add_finrank_ker (mergeQ s t q)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (wedgeQ s t q)
  rw [m.middle q, Module.finrank_prod] at h₁
  change _ = (finrank ℚ (groupQ s q) : ℤ) + (finrank ℚ (groupQ t q) : ℤ) -
    (finrank ℚ (groupQ (s ∩ t : Set A) q) : ℤ) +
      (finrank ℚ (LinearMap.ker (wedgeQ s t q)) : ℤ)
  omega

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
