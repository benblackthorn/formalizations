module

public import RFRankOnePoint
import RFFibreSpecialize
import Mathlib.RingTheory.Finiteness.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne

open Module Compactness Decone Fibre

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (η : I → ℂ)

omit [DecidableEq I] in
/-- Two points agree over every test algebra, including rings with nilpotents. -/
theorem unique (hn : finrank ℂ E = 1) {A : Type*} [CommRing A] [Algebra ℂ A]
    (x y : Point (P.equations η) A) : x = y := by
  let := no_tangent P hn
  have hh (v : Point (P.equations η) A) (i : I) :
      algebraMap ℂ A (L i P.o) * v.val (.inr i) = 1 := by
    have h := v.property (.inr i)
    rw [P.polynomial_eval] at h
    change P.atCoords (P.x v.val) (L i) * v.val (.inr i) - 1 = 0 at h
    rw [constant P hn] at h
    exact sub_eq_zero.mp h
  apply Subtype.ext
  funext j
  rcases j with k | i
  · exact isEmptyElim k
  · calc
      _ = x.val (.inr i) * (algebraMap ℂ A (L i P.o) * y.val (.inr i)) := by
        rw [hh y, mul_one]
      _ = (algebraMap ℂ A (L i P.o) * x.val (.inr i)) * y.val (.inr i) := by ac_rfl
      _ = _ := by rw [hh x, one_mul]

omit [DecidableEq I] in
theorem decone (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) :
    Nonempty (P.Scheme η ≃ₐ[ℂ] ℂ) := by
  obtain ⟨p⟩ := point P η hn hl
  let ev := liftPoint (P.equations η) p
  let f := Algebra.ofId ℂ (P.Scheme η)
  have e : f.comp ev = AlgHom.id ℂ (P.Scheme η) :=
    ring_ext (P.equations η) (unique P η hn _ _)
  have hr : Function.LeftInverse f ev := fun x => DFunLike.congr_fun e x
  exact ⟨AlgEquiv.ofBijective ev ⟨hr.injective,
    fun c => ⟨algebraMap ℂ (P.Scheme η) c, ev.commutes c⟩⟩⟩

omit [DecidableEq I] in
theorem length (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) :
    Module.Finite ℂ (P.Scheme η) ∧ finrank ℂ (P.Scheme η) = 1 := by
  obtain ⟨e⟩ := decone P η hn hl
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
    e.toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℂ)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne
