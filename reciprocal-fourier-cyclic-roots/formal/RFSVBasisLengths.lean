module

public import RFSVFiniteFactors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Filter Topology Special FiniteFibre

variable {ι : Type*}

/-- Complex dimension of the local factor at a solution. -/
noncomputable abbrev pointLength (G : ι → MvPolynomial ι ℂ) (q : ι → ℂ) :=
  Module.finrank ℂ (PointFactor G q)

/-- The dimension of the selected summand is the sum of the lengths of
the original stalks. This also gives finiteness of every such stalk. -/
theorem roster_length (G : ι → MvPolynomial ι ℂ) (Z : Finset (ι → ℂ))
    (hf : Module.Finite ℂ (OriginalFactors G Z)) :
    (∀ q ∈ Z, Module.Finite ℂ (PointFactor G q)) ∧
    Module.finrank ℂ (OriginalFactors G Z) = ∑ q ∈ Z, pointLength G q := by
  classical
  let : Module.Finite ℂ (OriginalFactors G Z) := hf
  let each : ∀ q : Z, Module.Finite ℂ (PointFactor G q.val) :=
    fun q => Module.Finite.of_pi (R := ℂ) (fun z : Z => PointFactor G z.val) q
  refine ⟨fun q hq => each ⟨q, hq⟩, ?_⟩
  calc
    _ = ∑ q : Z, Module.finrank ℂ (PointFactor G q.val) :=
      Module.finrank_pi_fintype ℂ (M := fun q : Z => PointFactor G q.val)
    _ = _ := Finset.sum_coe_sort Z (pointLength G)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
