module

public import RFLossTags
public import Mathlib.Data.Fintype.BigOperators

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  (P : Patch L)

theorem sum_point_lengths {ι : Type*} (F : ι → MvPolynomial ι ℂ)
    [Module.Finite ℂ (CoordRing F)] [Fintype (solutions F)] :
    (∑ q : solutions F, FreeBasis.pointLength F q.val) = finrank ℂ (CoordRing F) := by
  classical
  let Z := (support_finite F).toFinset
  have he : ∀ q, q ∈ Z ↔ q ∈ solutions F := fun _ => (support_finite F).mem_toFinset
  let e := inputs F Z he
  calc
    _ = ∑ q : Z, FreeBasis.pointLength F q.val :=
      (e.sum_comp (fun q => FreeBasis.pointLength F q.val)).symm
    _ = ∑ q ∈ Z, FreeBasis.pointLength F q :=
      Finset.sum_coe_sort Z (FreeBasis.pointLength F)
    _ = _ := (total_length F Z he).2.symm

theorem total_cost [Module.Finite ℂ (P.Scheme w)] [Fintype (P.Zeros w)]
    [Fintype (Boundary L w)] :
    ∑ i : Tag P w, cost P w i = finrank ℂ (P.Scheme w) + Nat.card (Boundary L w) := by
  rw [Fintype.sum_sum_type]
  change (∑ q : P.Zeros w, FreeBasis.pointLength (P.equations w) q.val) +
    (∑ _ : Boundary L w, (1 : ℕ)) = _
  rw [sum_point_lengths, Nat.card_eq_fintype_card]
  simp

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
