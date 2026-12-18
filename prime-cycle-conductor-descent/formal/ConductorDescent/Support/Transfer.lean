module

public import ConductorDescent.Statements.ConjugateMean
public import ConductorDescent.Statements.Pairs
import ConductorDescent.SmallNorm.IntegralSums
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Changing embeddings in a sum of squared absolute values

The coefficient field need not contain every root of the lower
alphabet. Adjoin them first. This gives lifts of each signed sum
and its conjugate that work simultaneously for all embeddings.
-/

public section

namespace ConductorDescent.Support

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem extend (m : ℕ) (ι : K →+* ℂ) :
    ∃ σ : CyclotomicField m K →+* ℂ, ∀ x, σ (algebraMap K _ x) = ι x := by
  let : Algebra K ℂ := ι.toAlgebra
  let σ : CyclotomicField m K →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨σ.toRingHom, σ.commutes⟩

/-- The total is unchanged by passing from one embedding to the mean over all embeddings. -/
theorem sum_of_means {I : Type*} [Fintype I] {m n : ℕ} (hm : 0 < m) (ι : K →+* ℂ)
    (b : I → K) (hb : ∀ i, ι (b i) ∈ AddSubgroup.closure (roots m))
    (total : ∑ i, ι (b i) * star (ι (b i)) = (n : ℂ)) :
    ∑ i, conjugateMean (b i) = (n : ℝ) := by
  let : NeZero m := ⟨hm.ne'⟩
  let L := CyclotomicField m K
  let g : K →+* L := algebraMap K L
  have : IsCyclotomicExtension {m} K L := by
    convert! CyclotomicField.isCyclotomicExtension m K
  obtain ⟨σ, hσ⟩ := extend m ι
  have prim := IsCyclotomicExtension.zeta_spec m K L
  have lift (i : I) : ∃ y : L, ∀ τ : L →+* ℂ, τ y = star (τ (g (b i))) := by
    obtain ⟨x, y, hx, _, hy⟩ := SmallNorm.lift_sum σ prim (hb i)
    have eq : x = g (b i) := σ.injective (hx.trans (hσ _).symm)
    exact ⟨y, eq ▸ hy⟩
  choose y hy using lift
  have sum : (∑ i, g (b i) * y i) = (n : L) := by
    apply σ.injective
    simpa only [map_sum, map_mul, hy, g, L, hσ, map_natCast] using total
  have each (φ : K →+* ℂ) : (∑ i, ‖φ (b i)‖ ^ 2) = (n : ℝ) := by
    obtain ⟨τ, hτ⟩ := extend m φ
    have eq := congrArg τ sum
    apply Complex.ofReal_injective
    simpa only [map_sum, map_mul, hy, g, L, hτ, map_natCast, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
      Complex.ofReal_natCast] using eq
  have nonzero : (Fintype.card (K →+* ℂ) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  unfold conjugateMean
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_eq_iff nonzero).mpr (mul_comm _ _)

end ConductorDescent.Support
