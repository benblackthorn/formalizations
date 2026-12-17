module

public import PSCutData
import Mathlib.Algebra.Field.ZMod

/-! Linear coordinates for the main input and the answers at a cut. -/

public section
noncomputable section
open Classical Module
namespace PolynomialSums

variable {n m a t : ℕ}

/-- The main directions invisible to the cut have codimension equal to its pure rank. -/
private theorem main_directions_dimension (A : Submodule F (V (n + m) →ₗ[F] F))
    (hn : a + t = n) (hA : pureRank n m A = a) :
    finrank F (A.dualCoannihilator.map (mainBits n m)) = t := by
  have hann : (A.dualCoannihilator.map (mainBits n m)).dualAnnihilator =
      A.comap (mainBits n m).dualMap := by
    ext f
    conv_rhs => rw [Submodule.mem_comap, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := A)]
    rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
    constructor
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩
    · rintro h _ ⟨i, hi, rfl⟩
      exact h i hi
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (A.dualCoannihilator.map (mainBits n m))
  unfold pureRank at hA
  rw [hann, hA, finrank_pi, Fintype.card_fin, add_comm] at hdim
  exact Nat.add_left_cancel (hdim.trans hn.symm)

private theorem quotient_coordinates (D : Submodule F (V n)) (hd : a + finrank F D = n) :
    ∃ X : V n →ₗ[F] V a, X.range = ⊤ ∧ X.ker = D := by
  have hdim := D.finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_fin] at hdim
  let e : (V n ⧸ D) ≃ₗ[F] V a := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi, Fintype.card_fin]
    exact Nat.add_right_cancel (hdim.trans hd.symm))
  refine ⟨e.toLinearMap.comp D.mkQ, ?_, ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ D.range_mkQ, e.range]
  · rw [e.ker_comp, D.ker_mkQ]

/-- Extra answers distinguish cosets of the invisible subspace within each pure fiber. -/
private theorem extend_cut_answers (K : Submodule F (V n)) (X : V n →ₗ[F] V a)
    (hX : X.range = ⊤) (hK : K ≤ X.ker) :
    ∃ (r : ℕ) (Z : V n →ₗ[F] V r), (X.prod Z).ker = K ∧ (X.prod Z).range = ⊤ := by
  obtain ⟨W, hW⟩ := X.ker.exists_isCompl
  have hdim := (K ⊔ W).finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_fin] at hdim
  obtain ⟨Z, hZ, hkerZ⟩ := quotient_coordinates (K ⊔ W) hdim
  refine ⟨_, Z, ?_, ?_⟩
  · rw [LinearMap.ker_prod, hkerZ, inf_comm, sup_inf_assoc_of_le _ hK,
      hW.symm.inf_eq_bot, sup_bot_eq]
  · have hsum : X.ker ⊔ Z.ker = ⊤ := by
      rw [hkerZ, ← sup_assoc, sup_of_le_left hK, hW.sup_eq_top]
    rw [LinearMap.range_prod_eq hsum, hX, hZ, Submodule.prod_top]

/-- Cut answers determine the pure coordinates and leave every other main coordinate free. -/
theorem cut_coordinates : CutCoordinates := by
  intro n m a t hn A hA
  let main := mainBits n m
  let K := A.dualCoannihilator
  let D := K.map main
  have hmain : main.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨Fin.append x (0 : V m), funext (Fin.append_left x (0 : V m))⟩
  have hD : finrank F D = t := main_directions_dimension A hn hA
  obtain ⟨C, hC⟩ := D.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  rw [hD, finrank_pi, Fintype.card_fin] at hdim
  obtain ⟨P, hP, hkerP⟩ := quotient_coordinates D (a := a) (by rw [hD, hn])
  obtain ⟨Q, hQ, hkerQ⟩ := quotient_coordinates C hdim
  let split := LinearMap.equivProdOfSurjectiveOfIsCompl P Q hP hQ (by
    rw [hkerP, hkerQ]
    exact hC)
  let X := P.comp main
  let Y := Q.comp main
  have hX : X.range = ⊤ := (LinearMap.range_comp_of_range_eq_top P hmain).trans hP
  have hY : Y.range = ⊤ := (LinearMap.range_comp_of_range_eq_top Q hmain).trans hQ
  have hK : K ≤ X.ker := by
    rw [LinearMap.ker_comp, hkerP]
    exact Submodule.le_comap_map _ _
  obtain ⟨r, Z, hkerL, hL⟩ := extend_cut_answers K X hX hK
  refine ⟨r, split.symm, X.prod Z, Y, hkerL, ?_, fun i => (split.symm_apply_apply (main i)).symm⟩
  have hsum : (X.prod Z).ker ⊔ Y.ker = ⊤ := by
    rw [hkerL, ← LinearMap.map_eq_top_iff hY, Submodule.map_comp,
      LinearMap.map_eq_top_iff hQ, hkerQ]
    exact hC.sup_eq_top
  rw [← LinearMap.range_eq_top, LinearMap.range_prod_eq hsum, hL, hY, Submodule.prod_top]

end PolynomialSums
