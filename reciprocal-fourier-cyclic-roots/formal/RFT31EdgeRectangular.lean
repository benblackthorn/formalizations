module

public import RFT31EdgePresentation
public import RFCompactBounded
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Order.Compact

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open MvPolynomial

namespace Rect

open LabelledCircuit.Compactness

variable {J H : Type} (F : H → MvPolynomial J ℂ)

theorem polynomial_bound (hk : IsCompact (points F ℂ)) :
    BoundedReadings (quotient F) := by
  intro a
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span (Set.range F)) a
  change cls F p = a at hp
  obtain ⟨M, hM⟩ := hk.bddAbove_image (continuous_eval p).norm.continuousOn
  refine ⟨M, ?_⟩
  intro φ
  rw [← hp, read_position]
  exact hM (Set.mem_image_of_mem _ (position_solution F ℂ φ))

/-- Prime ideal given by the kernel of complex point evaluation. -/
noncomputable abbrev pointPrime (q : points F ℂ) : PrimeSpectrum (quotient F) :=
  ⟨RingHom.ker (evaluation F ℂ q).toRingHom,
    RingHom.ker_isPrime (evaluation F ℂ q).toRingHom⟩

theorem pointPrime_injective : Function.Injective (pointPrime F) := by
  intro q r he
  apply Subtype.ext
  funext i
  let p : MvPolynomial J ℂ := X i - C (q.val i)
  have hp : cls F p ∈ (pointPrime F q).asIdeal := by
    change evaluation F ℂ q (cls F p) = 0
    rw [eval_class]
    simp only [p, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at hp
  change evaluation F ℂ r (cls F p) = 0 at hp
  rw [eval_class] at hp
  simp only [p, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply] at hp
  exact (sub_eq_zero.mp hp).symm

theorem finite_of_compact [Finite J] (hk : IsCompact (points F ℂ)) :
    Module.Finite ℂ (quotient F) ∧ (points F ℂ).Finite := by
  let : Module.Finite ℂ (quotient F) := finite_of_bounded (polynomial_bound F hk)
  let : IsArtinianRing (quotient F) := IsArtinianRing.of_finite ℂ (quotient F)
  exact ⟨inferInstance, Set.finite_coe_iff.mp (Finite.of_injective _ (pointPrime_injective F))⟩

end Rect

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
