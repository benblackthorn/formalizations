module

public import Cyc22TwelveEntry
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Actual row dependence; no assertion that the displayed coefficients are unique. -/
@[expose] def dropRows {I J : Type} [Fintype I] (M : I → J → ℂ) : Prop :=
  ∃ c : I → ℂ, (∃ i, c i ≠ 0) ∧ ∀ j, ∑ i, c i * M i j = 0

theorem row_criterion {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    M.rank < Fintype.card I ↔ dropRows (fun i j => M i j) := by
  classical
  constructor
  · intro h
    have hdep : ¬ LinearIndependent ℂ M.row := by
      intro a
      exact h.ne a.rank_matrix
    obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp hdep
    refine ⟨c, hn, fun j => ?_⟩
    have he := congrFun hc j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      using he
  · rintro ⟨c, ⟨i, hi⟩, hc⟩
    refine lt_of_le_of_ne M.rank_le_card_height ?_
    intro hr
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
      (fun k => if k = i then 1 else 0)
    apply hi
    calc
      c i = ∑ k, c k * (if k = i then 1 else 0) := by simp
      _ = ∑ k, c k * (M.mulVec v) k := by rw [hv]
      _ = ∑ k, ∑ j, (c k * M k j) * v j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ k, c k * M k j) * v j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp [hc]

/-- Fourier entries factored into parity signs and residue phases. -/
@[expose] def crtRows (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) (i : ↥U) (j : ↥V) :
    ℂ := sign (parity i.val) (parity j.val) * phase q (residue i.val * residue j.val)

theorem positive_entry_drop (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔ dropRows (crtRows q U V) := by
  have h := row_criterion (c22OrderedFourierMinor q U V)
  rw [Fintype.card_coe] at h
  simpa only [dropRows, crtRows, entry] using h

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
