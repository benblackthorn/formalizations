module

public import RFT41OrdinaryChains

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

universe u

variable {W X Y W' X' Y' : Type u}
  [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup W'] [AddCommGroup X'] [AddCommGroup Y']
  [Module ℚ W] [Module ℚ X] [Module ℚ Y]
  [Module ℚ W'] [Module ℚ X'] [Module ℚ Y']

/-- Exactness passes through the two commuting squares on either side. -/
theorem move_exact (e : W ≃ₗ[ℚ] W') (j : X ≃ₗ[ℚ] X') (k : Y ≃ₗ[ℚ] Y')
    {f : W →ₗ[ℚ] X} {g : X →ₗ[ℚ] Y} {a : W' →ₗ[ℚ] X'} {b : X' →ₗ[ℚ] Y'}
    (he : LinearMap.range f = LinearMap.ker g)
    (hf : ∀ x, j (f x) = a (e x)) (hg : ∀ x, k (g x) = b (j x)) :
    LinearMap.range a = LinearMap.ker b := by
  ext z
  obtain ⟨y, rfl⟩ := j.surjective z
  rw [LinearMap.mem_ker, ← hg y]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := e.surjective x
    have hu := j.injective ((hf u).trans hx)
    have hy : y ∈ LinearMap.range f := ⟨u, hu⟩
    rw [he, LinearMap.mem_ker] at hy
    rw [hy, map_zero]
  · intro h
    have hy : y ∈ LinearMap.ker g :=
      LinearMap.mem_ker.mpr (k.injective (h.trans (map_zero k).symm))
    rw [← he] at hy
    obtain ⟨u, hu⟩ := hy
    exact ⟨e u, (hf u).symm.trans (congrArg j hu)⟩

theorem move_onto (j : X ≃ₗ[ℚ] X') (k : Y ≃ₗ[ℚ] Y')
    {g : X →ₗ[ℚ] Y} {b : X' →ₗ[ℚ] Y'} (he : Function.Surjective g)
    (hg : ∀ x, k (g x) = b (j x)) : Function.Surjective b := by
  intro z
  obtain ⟨y, rfl⟩ := k.surjective z
  obtain ⟨x, rfl⟩ := he y
  exact ⟨j x, (hg x).symm⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
