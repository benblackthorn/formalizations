module

public import RFDeletionWeights
public import RFT41ColoopSpan
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

variable {w : I → ℂ}

/-- Over an arbitrary test algebra, one nonzero complex weight
forces the marked inverse to vanish. The inverse relation finishes. -/
theorem impossible_point (hd : Separated L d) (hw : w d ≠ 0)
    {A : Type*} [CommRing A] [Algebra ℂ A] {α : Dual ℂ E}
    (p : Normal L α w A) : (0 : A) = 1 := by
  obtain ⟨v, hne, hv⟩ := separate_vector d hd
  have hc := DFunLike.congr_fun p.critical v
  have hold (i : I) (hi : i ≠ d) : (w i * L i v) • p.h i = 0 := by
    rw [hv i hi, mul_zero, zero_smul]
  have he : (w d * L d v) • p.h d = 0 := by
    rw [form_apply, LinearMap.zero_apply, Fintype.sum_eq_single d hold] at hc
    exact hc
  have hm := congrArg (fun z : A => (w d * L d v)⁻¹ • z) he
  change (w d * L d v)⁻¹ • ((w d * L d v) • p.h d) =
    (w d * L d v)⁻¹ • (0 : A) at hm
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hw hne), one_smul, smul_zero] at hm
  have hi := p.reciprocal d
  rw [hm, mul_zero] at hi
  exact hi

theorem coloop_algebra (hd : Separated L d) (hw : Good L w) :
    Module.Finite ℂ (P.Scheme w) ∧ finrank ℂ (P.Scheme w) = 0 := by
  let p := P.decode w hw.2.1 (ordinaryPoint P w (P.Scheme w) (generic (P.equations w)))
  have hz : (0 : P.Scheme w) = 1 := impossible_point d hd (hw.1 d) p
  have vanish (x : P.Scheme w) : x = 0 := by rw [← one_mul x, ← hz, zero_mul]
  let : Subsingleton (P.Scheme w) :=
    ⟨fun x y => (vanish x).trans (vanish y).symm⟩
  exact ⟨Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] P.Scheme w)
    (fun x => ⟨0, Subsingleton.elim _ _⟩), Module.finrank_zero_of_subsingleton⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
