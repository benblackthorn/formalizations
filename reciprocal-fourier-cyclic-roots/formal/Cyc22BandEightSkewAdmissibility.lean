module

public import Cyc22BandEightSkewBranchMembership
public import Cyc22SquareIncidence
public import Cyc22SquareSlack

import Mathlib.Data.Fintype.Sets

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped Classical
open AdjFold.Twelve (opp opp_ne)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
attribute [local irreducible] skewNecessaryMasks ConstantColumns.columns

/-- The two actual short-row keys are both in the majority row layer.
This is the literal physical overlap two, not column support after a
transposition. -/
theorem skewRowY_subset_major (t : Fin 3) (o r : K) (hr : r ≠ 0) :
    skewRowY t o r ⊆ (skewRowOmit o r)ᶜ := by
  have base : skewHalfGap t ∉ standardSkewRow ∧ -skewHalfGap t ∉ standardSkewRow :=
    (by decide : ∀ i : Fin 3, skewHalfGap i ∉ standardSkewRow ∧
      -skewHalfGap i ∉ standardSkewRow) t
  intro u hu
  apply Finset.mem_compl.mpr
  intro hz
  obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (show u ∈ standardSkewRow.image (fun x => o+r*x) from hz)
  simp only [skewRowY,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with he | he
  · have zread : z = skewHalfGap t := mul_left_cancel₀ hr (add_left_cancel (e.trans he))
    exact base.1 (zread ▸ hz)
  · have h : o+r*z = o+r*(-skewHalfGap t) := by
      rw [mul_neg,← sub_eq_add_neg]
      exact e.trans he
    have zread : z = -skewHalfGap t := mul_left_cancel₀ hr (add_left_cancel h)
    exact base.2 (zread ▸ hz)

private theorem oriented_total (S : Shore) (b : Fin 2) (n m : ℕ)
    (h₁ : (keys S b).card=n) (h₂ : (keys S (opp b)).card=m) :
    S.card=n+m := by
  rcases bits b with rfl | rfl
  · rw [show opp (0 : Fin 2) = 1 by decide] at h₂
    rw [← key_total S,h₁,h₂]
  · rw [show opp (1 : Fin 2) = 0 by decide] at h₂
    rw [← key_total S,h₁,h₂,Nat.add_comm]

private theorem oriented_overlap (U : Shore) (a : Fin 2)
    (sub : keys U (opp a) ⊆ keys U a) :
    doubles U = (keys U (opp a)).card := by
  rcases bits a with rfl | rfl
  · rw [show opp (0 : Fin 2) = 1 by decide] at sub ⊢
    rw [← key_inter U,Finset.inter_eq_right.mpr sub]
  · rw [show opp (1 : Fin 2) = 0 by decide] at sub ⊢
    rw [← key_inter U,Finset.inter_eq_left.mpr sub]

/-- Structural facts of each parametrized original ordered mask, in both
orientations. Does not require a Fourier root, evaluation, or rank drop. -/
theorem skewNecessaryMaskOf_admissible (p : SkewMaskParam) :
    let T := skewNecessaryMaskOf p
    T ∈ shape 8 8 ∧ Fits T ∧ T.swap ∈ shape 8 8 ∧ Fits T.swap ∧
      majority T.1 = 6 ∧ majority T.2 = 5 ∧ doubles T.1 = 2 ∧ doubles T.2 = 0 := by
  rcases p with ⟨⟨t,beta,oC,m⟩,a,oR,j⟩
  let U := skewRowShore t (a,oR,j)
  let V := skewColumnShore (t,beta,oC,m)
  have p : (U,V) ∈ skewNecessaryMasks := by
    rw [skewNecessaryMasks,mem_image_univ_iff_mem_range,Set.mem_range]
    exact ⟨((t,beta,oC,m),(a,oR,j)),rfl⟩
  obtain ⟨u6,v5,v0,_⟩ := skewNecessaryMasks_structure p
  have X : keys U a = (skewRowOmit oR (canonicalSkewStep j))ᶜ := skewRow_major_read t a oR j
  have Y : keys U (opp a) = skewRowY t oR (canonicalSkewStep j) :=
    skewRow_minor_read t a _ oR j (opp_ne a)
  have C : keys V beta = skewColumnMajor t oC m.val := skewColumn_major_read t beta oC m
  have N : keys V (opp beta) = skewColumnMinor t oC m.val :=
    skewColumn_minor_read t beta _ oC m (opp_ne beta)
  have X6 : (keys U a).card = 6 := by rw [X,skewRow_card_major]
  have Y2 : (keys U (opp a)).card = 2 := by rw [Y,skewRow_card_minor]
  have C5 : (keys V beta).card = 5 := by rw [C,skewColumn_card_major]
  have N3 : (keys V (opp beta)).card = 3 := by rw [N,skewColumn_card_minor]
  have u8 : U.card = 8 := oriented_total U a 6 2 X6 Y2
  have v8 : V.card = 8 := oriented_total V beta 5 3 C5 N3
  have sub : keys U (opp a) ⊆ keys U a := by
    rw [X,Y]
    exact skewRowY_subset_major t oR _ (canonicalSkewStep_nonzero j)
  have u2 : doubles U = 2 := (oriented_overlap U a sub).trans Y2
  refine ⟨mem_shape.mpr ⟨u8,v8⟩,?_,mem_shape.mpr ⟨v8,u8⟩,?_,u6,v5,u2,v0⟩
  · change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
    rw [u6,v0,v8,u2,v5]
    decide
  · change majority V + doubles U ≤ U.card ∧ doubles V + majority U ≤ U.card
    rw [v5,u2,u8,v0,u6]
    decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
