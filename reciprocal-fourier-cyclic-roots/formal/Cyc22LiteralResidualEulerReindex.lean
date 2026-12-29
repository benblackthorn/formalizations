module

public import Cyc22ActualCentralResidualCorank
public import RFProtected_Legendre_Kary_Signed_ProjectiveDeconeLengthInput
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

/-! Reindex the actual C22 projective rank Euler sum by all literal ordered residual pairs
(U,V)=(J,Iᶜ). The correction has a plus sign in projectiveRankEuler, before the outer
generic-degree minus sign. The uniform term is also written in residual coordinates, with its
original central-corank readback. Every labelled pair is retained, with no orbit,
transpose/complement fold, numerical evaluation, geometry, or Lean run. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Ordered pairs of subsets of the twenty-two physical sites. -/
abbrev C22OrderedSiteMasks := Finset (Fin 22) × Finset (Fin 22)

theorem c22SelectedTaggedLabels_eq_disjSum (I J : Finset (Fin 22)) :
    c22SelectedTaggedLabels I J = I.disjSum J := by
  apply Finset.ext
  intro l
  cases l with
  | inl i => simp only [c22Inl_mem_selectedTaggedLabels, Finset.inl_mem_disjSum]
  | inr j => simp only [c22Inr_mem_selectedTaggedLabels, Finset.inr_mem_disjSum]

theorem c22SelectedTaggedLabels_card (I J : Finset (Fin 22)) :
    (c22SelectedTaggedLabels I J).card = I.card + J.card := by
  rw [c22SelectedTaggedLabels_eq_disjSum, Finset.card_disjSum]

theorem c22Site_compl_compl (I : Finset (Fin 22)) : (Iᶜ)ᶜ = I := by
  apply Finset.ext
  intro a
  simp only [Finset.mem_compl, not_not]

/-- Ordered (selected coordinate, selected Fourier) to ordered
(residual Fourier row, unselected coordinate column). -/
@[expose] def c22SelectedResidualMaskEquiv : C22OrderedSiteMasks ≃ C22OrderedSiteMasks where
  toFun p := (p.2, p.1ᶜ)
  invFun p := (p.2ᶜ, p.1)
  left_inv := by
    rintro ⟨I, J⟩
    change ((Iᶜ)ᶜ, J) = (I, J)
    rw [c22Site_compl_compl]
  right_inv := by
    rintro ⟨U, V⟩
    change (U, (Vᶜ)ᶜ) = (U, V)
    rw [c22Site_compl_compl]

/-- Equivalence splitting tagged labels into the two residual site masks. -/
@[expose] def c22LabelResidualMaskEquiv : Finset FourierTag22 ≃ C22OrderedSiteMasks :=
  (Finset.sumEquiv (α := Fin 22) (β := Fin 22)).toEquiv.trans c22SelectedResidualMaskEquiv

theorem c22LabelResidualMaskEquiv_symm_apply (U V : Finset (Fin 22)) :
    c22LabelResidualMaskEquiv.symm (U, V) = c22SelectedTaggedLabels Vᶜ U := by
  change (Vᶜ).disjSum U = c22SelectedTaggedLabels Vᶜ U
  exact (c22SelectedTaggedLabels_eq_disjSum Vᶜ U).symm

theorem c22_compl_card_add_card (I : Finset (Fin 22)) : (Iᶜ).card + I.card = 22 := by
  simpa only [Finset.compl_eq_univ_sdiff, Finset.card_univ, Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)

theorem c22_selectedEulerSign_eq_residualEulerSign (I J : Finset (Fin 22)) :
    (-1 : ℤ) ^ (I.card + J.card) = (-1 : ℤ) ^ (J.card + (Iᶜ).card) := by
  have hTotal : I.card + (Iᶜ).card = 22 :=
    (Nat.add_comm _ _).trans (c22_compl_card_add_card I)
  have hProd : (-1 : ℤ) ^ I.card * (-1 : ℤ) ^ (Iᶜ).card = 1 := by
    rw [← pow_add, hTotal]; decide
  have hSquare : (-1 : ℤ) ^ I.card * (-1 : ℤ) ^ I.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
  have hEq : (-1 : ℤ) ^ I.card = (-1 : ℤ) ^ (Iᶜ).card := by
    calc
      _ = (-1 : ℤ) ^ I.card * 1 := (mul_one _).symm
      _ = (-1 : ℤ) ^ I.card * ((-1 : ℤ) ^ I.card * (-1 : ℤ) ^ (Iᶜ).card) := by rw [hProd]
      _ = _ := by rw [← mul_assoc, hSquare, one_mul]
  rw [pow_add, pow_add, hEq]
  exact mul_comm _ _

theorem c22_selectedUniformCorank_eq_residualUniformCorank (I J : Finset (Fin 22)) :
    (22 : ℤ) - ((min 22 (I.card + J.card) : ℕ) : ℤ) =
      ((Iᶜ).card : ℤ) - ((min J.card (Iᶜ).card : ℕ) : ℤ) := by
  have hCard := c22_compl_card_add_card I
  rcases le_total J.card (Iᶜ).card with h | h
  · have hSize : I.card + J.card ≤ 22 := by omega
    rw [min_eq_right hSize, min_eq_left h]; omega
  · have hSize : 22 ≤ I.card + J.card := by omega
    rw [min_eq_left hSize, min_eq_right h]; omega

/-- Signed column count less rank of the selected Fourier minor. -/
@[expose] def c22LiteralResidualEulerTerm (q : C22ProjectiveRoot) (p : C22OrderedSiteMasks) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card) *
    ((p.2.card : ℤ) - ((c22OrderedFourierMinor q p.1 p.2).rank : ℤ))

/-- Uniform Euler contribution using the smaller mask size as the rank. -/
@[expose] def c22LiteralResidualUniformEulerTerm (p : C22OrderedSiteMasks) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card) *
    ((p.2.card : ℤ) - ((min p.1.card p.2.card : ℕ) : ℤ))

/-- Signed difference between maximal and actual Fourier minor rank. -/
@[expose] def c22LiteralResidualSignedDeficit (q : C22ProjectiveRoot)
    (p : C22OrderedSiteMasks) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card) *
    (((min p.1.card p.2.card : ℕ) : ℤ) - ((c22OrderedFourierMinor q p.1 p.2).rank : ℤ))

theorem c22Physical_projectiveRankEuler_eq_literalResidualSum (q : C22ProjectiveRoot) :
    (c22PhysicalProjectiveDecone q).projectiveRankEuler =
      ∑ p : C22OrderedSiteMasks, c22LiteralResidualEulerTerm q p := by
  unfold ProjectiveDeconeData.projectiveRankEuler
  rw [Finset.powerset_univ]
  apply Fintype.sum_equiv c22LabelResidualMaskEquiv
  intro E
  let I := E.toLeft
  let J := E.toRight
  have hMask : c22SelectedTaggedLabels I J = E :=
    (c22SelectedTaggedLabels_eq_disjSum I J).trans (Finset.toLeft_disjSum_toRight (u := E))
  have hCard : E.card = I.card + J.card := (Finset.card_toLeft_add_card_toRight (u := E)).symm
  have hCorank : (22 : ℤ) - ((c22PhysicalProjectiveDecone q).centralRank E : ℤ) =
      ((Iᶜ).card : ℤ) - ((c22OrderedFourierMinor q J (Iᶜ)).rank : ℤ) := by
    calc
      _ = (22 : ℤ) -
          ((c22PhysicalProjectiveDecone q).centralRank (c22SelectedTaggedLabels I J) : ℤ) :=
        congrArg (fun M : Finset FourierTag22 =>
          (22 : ℤ) - ((c22PhysicalProjectiveDecone q).centralRank M : ℤ)) hMask.symm
      _ = _ := c22CentralCorank_eq_residualColumnCorank q I J
  change (-1 : ℤ) ^ E.card *
      ((Fintype.card (Fin 22) : ℤ) - ((c22PhysicalProjectiveDecone q).centralRank E : ℤ)) =
    (-1 : ℤ) ^ (J.card + (Iᶜ).card) *
      (((Iᶜ).card : ℤ) - ((c22OrderedFourierMinor q J (Iᶜ)).rank : ℤ))
  rw [Fintype.card_fin, Nat.cast_ofNat, hCard,
    c22_selectedEulerSign_eq_residualEulerSign I J, hCorank]

theorem c22LiteralResidualEulerTerm_eq_uniform_add_deficit (q : C22ProjectiveRoot)
    (p : C22OrderedSiteMasks) :
    c22LiteralResidualEulerTerm q p =
      c22LiteralResidualUniformEulerTerm p + c22LiteralResidualSignedDeficit q p := by
  unfold c22LiteralResidualEulerTerm c22LiteralResidualUniformEulerTerm
  unfold c22LiteralResidualSignedDeficit
  rw [← mul_add]
  exact congrArg (fun n : ℤ => (-1 : ℤ) ^ (p.1.card + p.2.card) * n) (by omega)

/-- Uniform part plus the signed residual correction, before the
outer beta sign. Neither sum is folded or evaluated. -/
theorem c22Physical_projectiveRankEuler_eq_uniform_add_literalResidual (q : C22ProjectiveRoot) :
    (c22PhysicalProjectiveDecone q).projectiveRankEuler =
      (∑ p : C22OrderedSiteMasks, c22LiteralResidualUniformEulerTerm p) +
        (∑ p : C22OrderedSiteMasks, c22LiteralResidualSignedDeficit q p) := by
  calc
    _ = ∑ p : C22OrderedSiteMasks, c22LiteralResidualEulerTerm q p :=
      c22Physical_projectiveRankEuler_eq_literalResidualSum q
    _ = ∑ p : C22OrderedSiteMasks,
        (c22LiteralResidualUniformEulerTerm p + c22LiteralResidualSignedDeficit q p) :=
      Finset.sum_congr rfl (fun p _ => c22LiteralResidualEulerTerm_eq_uniform_add_deficit q p)
    _ = _ := Finset.sum_add_distrib

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
