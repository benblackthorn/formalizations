module

public import RFMonicPrior
public import RFSVKoszulRegular
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder

open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {A ι : Type*} [CommRing A]

theorem relation (I : Ideal (MvPolynomial ι A))
    [Module.Finite A (MvPolynomial ι A ⧸ I)] (i : ι) :
    ∃ p : A[X], p.Monic ∧ plug p i ∈ I := by
  obtain ⟨p, hp, hz⟩ := IsIntegral.of_finite A (Ideal.Quotient.mk I (MvPolynomial.X i))
  refine ⟨p, hp, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [plug, hom_eval₂]
  rw [← Ideal.Quotient.mk_comp_algebraMap A I, MvPolynomial.algebraMap_eq] at hz
  exact hz

/-- The equations plus the parameter span an ideal containing a
sequence of separate monic rows. No characters are chosen. -/
theorem build [Fintype ι] (a : A) (J : Ideal (MvPolynomial ι A))
    [Module.Finite A (MvPolynomial ι A ⧸ (J ⊔ Ideal.span {MvPolynomial.C a}))] :
    Nonempty (Ladder J (MvPolynomial.C a) (Fintype.card ι)) := by
  classical
  let e := (Fintype.equivFin ι).symm.toEmbedding
  choose p hp hq using relation (J ⊔ Ideal.span {MvPolynomial.C a})
  let h := word e p
  refine ⟨{ I := initialIdeal (MvPolynomial.C a) h
            h := h
            start := initial_zero _ _
            step := fun k _ => initial_succ _ _ k
            represent := ?_
            regular := next_regular a e p hp }⟩
  intro k hk
  have hi : Ideal.span {MvPolynomial.C a} ≤ initialIdeal (MvPolynomial.C a) h k :=
    (Ideal.span_singleton_le_iff_mem _).mpr (initial_contains _ _ k).1
  exact (sup_le_sup (le_refl J) hi) (show h k ∈ J ⊔ Ideal.span {MvPolynomial.C a} by
    change word e p k ∈ _
    rw [word_at e p k hk]
    exact hq (e ⟨k, hk⟩))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.MonicLadder
