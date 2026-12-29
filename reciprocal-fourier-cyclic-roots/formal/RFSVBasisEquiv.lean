module

public import RFSVBasisCoordinates
import Mathlib.RingTheory.Ideal.Span

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

omit [Algebra ℂ B] [IsScalarTower ℂ ℂ[X] B] in
theorem specialize_zero (ε : ℂ) (x : B) (hx : reduceAt ε B x = 0) :
    fibreCoords β ε x = 0 := by
  have h : x ∈ baseIdeal ε B := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [baseIdeal, parameterIdeal, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  rw [← Algebra.smul_def] at hy
  funext i
  rw [hy, fibreCoords, _root_.map_smul, Pi.smul_apply, smul_eq_mul,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, Pi.zero_apply]

theorem assemble_bijective (ε : ℂ) : Function.Bijective (assemble β ε) := by
  constructor
  · intro x y h
    have hz : reduceAt ε B (constantRep β (x - y)) = 0 := by
      rw [← assemble_constant, map_sub, h, sub_self]
    have he := specialize_zero β ε _ hz
    rwa [specialize_constant, sub_eq_zero] at he
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fibreCoords β ε x, assemble_specialize β ε x⟩

/-- The free basis specializes at every parameter, not only generically. -/
noncomputable def fibreBasis (ε : ℂ) : Col n ≃ₗ[ℂ] AtLevel ε B :=
  { assemble β ε, Equiv.ofBijective (assemble β ε) (assemble_bijective β ε) with }

theorem fibreBasis_apply (ε : ℂ) (c : Col n) :
    fibreBasis β ε c = ∑ i, c i • reduceAt ε B (β i) := assemble_apply β ε c

theorem fibreBasis_specialize (ε : ℂ) (x : B) :
    fibreBasis β ε (fibreCoords β ε x) = reduceAt ε B x :=
  assemble_specialize β ε x

theorem fibreBasis_constant (ε : ℂ) (c : Col n) :
    fibreBasis β ε c = reduceAt ε B (constantRep β c) :=
  assemble_constant β ε c

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
