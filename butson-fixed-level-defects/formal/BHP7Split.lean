module

public import BHP7Rebuild
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

/-! The pair of *common* eigenspaces, not a sum of ranks over units. -/

noncomputable section
namespace Butson.EightGap

variable {U E J : Type} [Fintype E] [LinearOrder J] (B : U → Matrix E E ℂ)

theorem restore_take (X : joint B J) : restore B (takePair B X) = X := by
  apply Subtype.ext
  funext a b
  change fill B (takePair B X) a b = X.val a b
  rcases lt_trichotomy a b with lt | eq | gt
  · rw [fill_up B _ a b lt]
    funext i
    simp only [takePair, edgeModes, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · subst b
    exact fill_diag B (takePair B X) a
  · rw [fill_down B _ b a gt]
    funext i
    simp only [takePair, edgeModes, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem take_restore (P : DataPair B J) : takePair B (restore B P) = P := by
  apply Prod.ext
  · funext a
    exact Subtype.ext (fill_diag B P a)
  · funext p
    rcases p with ⟨⟨a,b⟩,l⟩
    change a < b at l
    apply Prod.ext
    · apply Subtype.ext
      change fill B P a b + fill B P b a = (P.2 ⟨(a,b),l⟩).1.val
      rw [fill_up B _ a b l, fill_down B _ a b l]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · apply Subtype.ext
      change fill B P a b - fill B P b a = (P.2 ⟨(a,b),l⟩).2.val
      rw [fill_up B _ a b l, fill_down B _ a b l]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Linear equivalence between the interchange equations and independent signed modes. -/
def splitModes (J : Type) [LinearOrder J] : joint B J ≃ₗ[ℂ] DataPair B J where
  toFun := takePair B
  invFun := restore B
  left_inv := restore_take B
  right_inv := take_restore B
  map_add' X Y := by
    apply Prod.ext
    · funext a; rfl
    · funext p
      let a := p.val.1
      let b := p.val.2
      apply Prod.ext
      · apply Subtype.ext
        change X.val a b + Y.val a b + (X.val b a + Y.val b a) =
          X.val a b + X.val b a + (Y.val a b + Y.val b a)
        funext i; simp only [Pi.add_apply]; ring
      · apply Subtype.ext
        change X.val a b + Y.val a b - (X.val b a + Y.val b a) =
          X.val a b - X.val b a + (Y.val a b - Y.val b a)
        funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  map_smul' c X := by
    apply Prod.ext
    · funext a; rfl
    · funext p
      apply Prod.ext
      · exact Subtype.ext (smul_add c (X.val p.val.1 p.val.2) (X.val p.val.2 p.val.1)).symm
      · exact Subtype.ext (smul_sub c (X.val p.val.1 p.val.2) (X.val p.val.2 p.val.1)).symm

theorem joint_rank (J : Type) [LinearOrder J] [Fintype J] :
    Module.finrank ℂ (joint B J) =
      Fintype.card J * Module.finrank ℂ (mode B 1) + Fintype.card (Edge J) *
        (Module.finrank ℂ (mode B 1) + Module.finrank ℂ (mode B (-1))) := by
  rw [LinearEquiv.finrank_eq (splitModes B J)]
  unfold DataPair
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

end Butson.EightGap
end
