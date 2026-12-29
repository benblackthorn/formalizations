module

public import RFC2pNewtonPhysicalLabels
public import RFC2pDigitsTransfer
public import RFC2pNewtonFoldedRank
import Mathlib.NumberTheory.Cyclotomic.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

open scoped NumberField

variable {p t d : ℕ} [Fact p.Prime] {U : Finset (Fin (2*p))}

theorem physical_field {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {w : K} (S : Split U)
    (hw : IsPrimitiveRoot w p) (φ : (𝓞 K) →+* ℂ) (hφ : Function.Injective φ)
    (ht : p = 2*t+1) (hd : 0 < d) (hlt : d < p) (V : Finset (Fin (2*p))) :
    d ≤ (labelled (-φ hw.toInteger) U V).rank ↔
    Visible ((lifted S.a S.b hw.toInteger S.x S.y
      (fun j : ↥V => j.val.val % p) (fun j => (-1)^(j.val.val % 2))).map
      (project ((p : 𝓞 K)^digits t))) d := by
  have he : Function.Injective (points S.a hw.toInteger S.x) := by
    unfold points Split.x
    refine residue_injective (U := U) hw.toInteger_isPrimitiveRoot ht
      (fun i : Fin S.a => S.e (Sum.inl i)) ?_ ?_
    · exact fun _ _ h => Sum.inl.inj (S.e.injective h)
    · intro i j
      rw [S.even,S.even]
  have ho : Function.Injective (points S.b hw.toInteger S.y) := by
    unfold points Split.y
    refine residue_injective (U := U) hw.toInteger_isPrimitiveRoot ht
      (fun i : Fin S.b => S.e (Sum.inr i)) ?_ ?_
    · exact fun _ _ h => Sum.inr.inj (S.e.injective h)
    · intro i j
      rw [S.odd,S.odd]
  have h := proper_test hw ht hd hlt S.x S.y
    (fun j : ↥V => j.val.val % p) (fun j => j.val.val % 2) he ho φ hφ
  have hmap : (labelled (-hw.toInteger) U V).map φ =
      labelled (-φ hw.toInteger) U V := by
    apply Matrix.ext
    intro i j
    simp only [labelled,Matrix.map_apply,map_pow,map_neg]
  rw [S.raw_eq hw.toInteger_isPrimitiveRoot.pow_eq_one V,← Matrix.submatrix_map,
    hmap,Matrix.rank_submatrix] at h
  exact h

/-- This table is evaluated directly in the specified whole-digit
quotient of the same root field, with no representative array. -/
@[expose] def physical {w : ℂ} (hw : IsPrimitiveRoot w p)
    (S : Split U) (t : ℕ) (V : Finset (Fin (2*p))) :=
  let ρ := project ((p : 𝓞 (rootField w))^digits t)
  lifted S.a S.b (ρ (rootInteger hw)) S.x S.y
    (fun j : ↥V => j.val.val % p) (fun j => (-1)^(j.val.val % 2))

theorem physical_iff {w : ℂ} (hw : IsPrimitiveRoot w p) (S : Split U)
    (ht : p = 2*t+1) (hd : 0 < d) (hlt : d < p) (V : Finset (Fin (2*p))) :
    d ≤ (labelled (-w) U V).rank ↔ Visible (physical hw S t V) d := by
  let : IsCyclotomicExtension {p} ℚ ↥(rootField w) :=
    hw.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField ↥(rootField w) :=
    IsCyclotomicExtension.numberField {p} ℚ ↥(rootField w)
  have h := physical_field S (generator_primitive hw) (complexEmbedding (rootField w).val)
    ((rootField w).val.injective.comp NumberField.RingOfIntegers.coe_injective)
    ht hd hlt V
  rw [proper_table (generator_primitive hw) S.a S.b t S.x S.y
    (fun j : ↥V => j.val.val % p) (fun j => j.val.val % 2)] at h
  exact h

end

end Legendre.Kary.Signed.C2pNewton.Digits
