module

public import PolynomialSums
import PSSeventhField
import Mathlib.FieldTheory.Finite.GaloisField

/-! Two small subfields at the splitting boundary. -/

public section
open Module
namespace PolynomialSums.Seventh

variable {n : ℕ} {K : Type} [Field K] [Algebra F K]

/-- The subfield of order `2 ^ d`, viewed as a vector subspace. -/
private theorem subfield_space {d : ℕ} (e : V n ≃ₗ[F] K) (hd : 0 < d) (hdn : d ∣ n) :
    ∃ D : Submodule F K, finrank F D = d ∧ 1 ∈ D ∧ ∀ a ∈ D, a ^ (2 ^ d) = a := by
  have : Finite K := Finite.of_equiv (V n) e.toEquiv
  have hK : finrank F K = n := by
    rw [← e.finrank_eq, finrank_pi, Fintype.card_fin]
  have hf : finrank F (GaloisField 2 d) = d := GaloisField.finrank 2 hd.ne'
  obtain ⟨i⟩ : Nonempty (GaloisField 2 d →ₐ[F] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rwa [hf, hK])
  have inj : Function.Injective i.toLinearMap := i.injective
  refine ⟨LinearMap.range i.toLinearMap, (LinearMap.finrank_range_of_inj inj).trans hf,
    ⟨1, map_one i⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  let := Fintype.ofFinite (GaloisField 2 d)
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 d hd.ne'
  change (i x) ^ (2 ^ d) = i x
  rw [← map_pow, ← hcard, FiniteField.pow_card]

/-- In odd dimension use the prime field, in even dimension the field of order four. -/
theorem small_field (e : V n ≃ₗ[F] K) :
    ∃ D : Submodule F K, finrank F D = (if 2 ∣ n then 2 else 1) ∧
      ∀ a ∈ D, a ^ 4 = a := by
  split
  · rename_i h
    obtain ⟨D, hd, _, h4⟩ := subfield_space e (by decide : 0 < 2) h
    exact ⟨D, hd, h4⟩
  · obtain ⟨D, hd, _, h2⟩ := subfield_space e (by decide : 0 < 1) (one_dvd n)
    refine ⟨D, hd, fun a ha => ?_⟩
    have he : a ^ 2 = a := h2 a ha
    rw [show 4 = 2 * 2 by rfl, pow_mul, he, he]

/-- Trace and the field of order sixteen in dimension divisible by four. -/
theorem fixed_points (e : V n ≃ₗ[F] K) (hd : 4 ∣ n) :
    (∃ T : K →ₗ[F] F, T ≠ 0 ∧ (∀ z : K, T (z ^ 2) = T z)) ∧
      ∃ R : Submodule F (V n), finrank F R = 4 ∧ e.symm 1 ∈ R ∧
        ∀ u ∈ R, (e u) ^ 16 = e u := by
  have : Finite K := Finite.of_equiv (V n) e.toEquiv
  obtain ⟨D, hD, h1, h16⟩ := subfield_space e (by decide : 0 < 4) hd
  let j := e.symm.toLinearMap.domRestrict D
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (e.symm.injective h)
  refine ⟨trace_data, LinearMap.range j, (LinearMap.finrank_range_of_inj hj).trans hD,
    ⟨⟨1, h1⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  change e (e.symm x) ^ 16 = e (e.symm x)
  rw [e.apply_symm_apply]
  exact h16 _ x.property

end PolynomialSums.Seventh
