module

public import Cyc22RankTwentyRetainedCenterConvolution
public import Cyc22RankTwentyPaleyMinorDiagonals
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Module.Submodule.Map

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement (c22R2PrimeCharacter_ne_zero)

/-! Start with the same primitive root, original A/B labels and original coefficient plane on
the subtype B. The supplied spectral lifts use all original keys, including the retained center.
Modulation is the exact invertible diagonal on the three literal input coefficients combined
with their ordering. Its pushforward has the same dimension, and the full-center Fourier
identity gives every annihilating 1+κχ row at the actual omitted labels Aᶜ. No sign-origin
proof, integral-plane reduction, rank obstruction or cap-ten missing-frequency/sum-zero premise.
For the actual q, instantiate xi at c22ActualCRTPrimeRoot q with its exact primitive root
theorem. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- Original field words for each vector of the three-key B
projection. The literal spectral sign including its center is
an explicit premise, not inferred from lattice data here. -/
@[expose] def C22Rank20OriginalPaleySpectralLifts
    (xi eps : ℂ) (m : ZMod 11) (A B : Finset (ZMod 11))
    (P : Submodule ℂ (↥B → ℂ)) : Prop :=
  ∀ c ∈ P, ∃ a b : ZMod 11 → ℂ,
    (∀ x : ZMod 11, x ∉ A → a x = 0) ∧
    (∀ x : ZMod 11, x ∉ B → b x = 0) ∧
    (∀ x : ↥B, b x.val = c x) ∧
    ∀ y : ZMod 11, fourierEval xi a y =
      c22Rank20RetainedCenterSign eps (y-m) * fourierEval xi b y

/-- Original B-label coordinates are scaled by the literal same-root
phase and then just read in the supplied order. -/
@[expose] def c22Rank20ModulatedBOrdering {K : Type*} [Field K]
    (xi : K) (hxi : IsPrimitiveRoot xi 11) (m : ZMod 11)
    (B : Finset (ZMod 11)) (columns : Fin 3 ≃ ↥B) :
    (↥B → K) ≃ₗ[K] (Fin 3 → K) where
  toFun := fun c j => c22R2PrimeCharacter xi (m*(columns j).val) * c (columns j)
  invFun := fun d z => (c22R2PrimeCharacter xi (m*z.val))⁻¹ * d (columns.symm z)
  left_inv := by
    intro c
    funext z
    change (c22R2PrimeCharacter xi (m*z.val))⁻¹ *
      (c22R2PrimeCharacter xi (m*(columns (columns.symm z)).val) *
        c (columns (columns.symm z))) = c z
    rw [columns.apply_symm_apply,← mul_assoc,
      inv_mul_cancel₀ (c22R2PrimeCharacter_ne_zero hxi _),one_mul]
  right_inv := by
    intro d
    funext j
    change c22R2PrimeCharacter xi (m*(columns j).val) *
      ((c22R2PrimeCharacter xi (m*(columns j).val))⁻¹ * d (columns.symm (columns j))) = d j
    rw [columns.symm_apply_apply,← mul_assoc,
      mul_inv_cancel₀ (c22R2PrimeCharacter_ne_zero hxi _),one_mul]
  map_add' c d := by
    funext j
    exact mul_add _ _ _
  map_smul' t c := by
    funext j
    change c22R2PrimeCharacter xi (m*(columns j).val) * (t*c (columns j)) =
      t*(c22R2PrimeCharacter xi (m*(columns j).val) * c (columns j))
    ring

/-- The actual omitted rows annihilate the pushforward of the
original, not an independently chosen or normalized, B-plane. -/
theorem c22Rank20_modulated_original_plane_paley_rows
    (xi eps : ℂ) (hxi : IsPrimitiveRoot xi 11) (m : ZMod 11)
    (A B : Finset (ZMod 11)) (rows : Fin 3 ≃ ↥(Aᶜ)) (columns : Fin 3 ≃ ↥B)
    (P : Submodule ℂ (↥B → ℂ)) (hLift : C22Rank20OriginalPaleySpectralLifts xi eps m A B P) :
    let e := c22Rank20ModulatedBOrdering xi hxi m B columns
    let Q := P.map e.toLinearMap
    Module.finrank ℂ Q = Module.finrank ℂ P ∧
      ∀ d ∈ Q, ∀ i : Fin 3, (∑ j : Fin 3, d j *
        c22Rank20PaleyEntry (c22Rank20PaleyKappa xi eps)
          (c22R3QuadraticSign ((rows i).val-(columns j).val))) = 0 := by
  classical
  intro e Q
  refine ⟨e.finrank_map_eq P,?_⟩
  intro d hd i
  obtain ⟨c,hc,hMap⟩ := Submodule.mem_map.mp hd
  obtain ⟨a,b,ha,hb,hCoeff,hSign⟩ := hLift c hc
  let x := (rows i).val
  have hx : x ∉ A := Finset.mem_compl.mp (rows i).property
  have hZero : c22R3ModulatedWord xi m a x = 0 := by
    simp only [c22R3ModulatedWord,ha x hx,mul_zero]
  have hFourier := c22Rank20_modulated_retainedCenter_convolution xi eps hxi a b m hSign x
  rw [hZero,mul_zero] at hFourier
  have hMod (j : Fin 3) : c22R3ModulatedWord xi m b (columns j).val = d j := by
    change c22R2PrimeCharacter xi (m*(columns j).val) * b (columns j).val = d j
    rw [hCoeff (columns j)]
    exact congrFun hMap j
  let f (y : ZMod 11) := c22R3ModulatedWord xi m b y *
    c22Rank20PaleyEntry (c22Rank20PaleyKappa xi eps) (c22R3QuadraticSign (x-y))
  have hPad : (∑ y ∈ B, f y) = ∑ y : ZMod 11, f y := by
    apply Finset.sum_subset (Finset.subset_univ B)
    intro y _ hy
    simp only [f,c22R3ModulatedWord,hb y hy,mul_zero,zero_mul]
  calc
    _ = ∑ j : Fin 3, f (columns j).val := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact congrArg (fun z : ℂ => z *
        c22Rank20PaleyEntry (c22Rank20PaleyKappa xi eps)
          (c22R3QuadraticSign (x-(columns j).val))) (hMod j).symm
    _ = ∑ y : ↥B, f y.val := Fintype.sum_equiv columns _ _ (fun _ => rfl)
    _ = ∑ y ∈ B, f y := Finset.sum_coe_sort B f
    _ = ∑ y : ZMod 11, f y := hPad
    _ = 0 := hFourier.symm

/-- Exact geometry receiver at a width-eight A and a literal
three-site B. The labels come only from Aᶜ and B. These are the
rows to be consumed by the separate three-key obstruction. -/
theorem c22Rank20_widthEight_threeKey_modulated_plane_rows
    (xi eps : ℂ) (hxi : IsPrimitiveRoot xi 11) (hEps : eps^2 = 1) (m : ZMod 11)
    (A B : Finset (ZMod 11)) (hA : A.card = 8) (hB : B.card = 3)
    (P : Submodule ℂ (↥B → ℂ)) (hLift : C22Rank20OriginalPaleySpectralLifts xi eps m A B P) :
    ∃ (rows : Fin 3 ≃ ↥(Aᶜ)) (columns : Fin 3 ≃ ↥B) (Q : Submodule ℂ (Fin 3 → ℂ)),
      Module.finrank ℂ Q = Module.finrank ℂ P ∧
      (c22Rank20PaleyKappa xi eps)^2 = -(11 : ℂ) ∧ c22Rank20PaleyKappa xi eps ≠ 0 ∧
      ∀ d ∈ Q, ∀ i : Fin 3, (∑ j : Fin 3, d j *
        c22Rank20PaleyEntry (c22Rank20PaleyKappa xi eps)
          (c22R3QuadraticSign ((rows i).val-(columns j).val))) = 0 := by
  have hC : (Aᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hA]
  let rows : Fin 3 ≃ ↥(Aᶜ) := (Finset.equivFinOfCardEq hC).symm
  let columns : Fin 3 ≃ ↥B := (Finset.equivFinOfCardEq hB).symm
  let Q := P.map (c22Rank20ModulatedBOrdering xi hxi m B columns).toLinearMap
  have hRows := c22Rank20_modulated_original_plane_paley_rows xi eps hxi m A B rows columns P hLift
  exact ⟨rows,columns,Q,hRows.1,c22Rank20_paleyKappa_sq xi eps hxi hEps,
    c22Rank20_paleyKappa_ne_zero xi eps hxi hEps,hRows.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
