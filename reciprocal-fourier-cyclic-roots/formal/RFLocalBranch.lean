module

public import RFLocalStalk
public import RFLocalVariation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
open Filter Topology

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T)

theorem one_point {J : Type*} (G : J → MvPolynomial J ℂ) (U : Set (J → ℂ))
    (Z : Finset (J → ℂ))
    (hz : ∀ q, q ∈ Z ↔ q ∈ U ∧ ∀ j, MvPolynomial.eval q (G j) = 0)
    (hf : ∀ q ∈ Z, Module.Finite ℂ (PointFactor G q))
    (hs : ∑ q ∈ Z, FreeBasis.pointLength G q = 1) :
    ∃ q ∈ U, (∀ j, MvPolynomial.eval q (G j) = 0) ∧
      Module.Finite ℂ (PointFactor G q) ∧ FreeBasis.pointLength G q = 1 ∧
      ∀ r ∈ U, (∀ j, MvPolynomial.eval r (G j) = 0) → r = q := by
  classical
  have hlo : Z.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hs
    exact zero_ne_one hs
  have hhi : Z.card ≤ 1 := by
    calc
      Z.card = ∑ _q ∈ Z, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ Z, FreeBasis.pointLength G q := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact point_pos G q ((hz q).mp hq).2 (hf q hq)
      _ = 1 := hs
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (le_antisymm hhi (Finset.one_le_card.mpr hlo))
  have hm : q ∈ Z := by rw [hq, Finset.mem_singleton]
  obtain ⟨hu, hr⟩ := (hz q).mp hm
  refine ⟨q, hu, hr, hf q hm, ?_, ?_⟩
  · rwa [hq, Finset.sum_singleton] at hs
  · intro r hru hrr
    have hh := (hz r).mpr ⟨hru, hrr⟩
    rwa [hq, Finset.mem_singleton] at hh

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
