module

public import Cyc22BandEightConstantRowsCount
public import Cyc22BandEightConstantColumnsCount
public import Cyc22SquareIncidence
public import Cyc22SquareSlack
public import Mathlib.Data.Finset.Prod

public section

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantMasks

open ConstantRows (rows rows_spec labelled_rows)
open ConstantColumns (columns columns_spec labelled_columns)

/-- Cartesian product of the constant row and column families. -/
@[expose] def original : Finset Masks := rows.product columns

attribute [local irreducible] rows columns original

theorem mem_original {U V : Shore} :
    (U,V) ∈ original ↔ U ∈ rows ∧ V ∈ columns := by
  rw [original, Finset.product_eq_sprod, Finset.mem_product]

theorem admissible {T : Masks} (h : T ∈ original) :
    T ∈ shape 8 8 ∧ Fits T ∧ T.swap ∈ shape 8 8 ∧ Fits T.swap ∧
    majority T.1 = 6 ∧ majority T.2 = 5 ∧
    (doubles T.1 = 1 ∨ doubles T.1 = 2) ∧ doubles T.2 = 0 := by
  rcases T with ⟨U,V⟩
  obtain ⟨hr,hc⟩ := mem_original.mp h
  obtain ⟨r,m,d⟩ := rows_spec hr
  obtain ⟨c,n,z⟩ := columns_spec hc
  refine ⟨mem_shape.mpr ⟨r,c⟩, ?_, mem_shape.mpr ⟨c,r⟩, ?_, m,n,d,z⟩
  · change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
    constructor <;> omega
  · change majority V + doubles U ≤ U.card ∧ doubles V + majority U ≤ U.card
    constructor <;> omega

theorem fibre (d : ℕ) :
    (original.filter fun T => doubles T.1 = d ∧ doubles T.2 = 0) =
      (rows.filter fun U => doubles U = d).product columns := by
  apply Finset.ext
  rintro ⟨U,V⟩
  simp only [original, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter]
  constructor
  · rintro ⟨⟨r,c⟩,e,_⟩
    exact ⟨⟨r,e⟩,c⟩
  · rintro ⟨⟨r,e⟩,c⟩
    exact ⟨⟨r,c⟩,e,(columns_spec c).2.2⟩

theorem labelled_masks :
    original.card = 242000 ∧
    (original.filter fun T => doubles T.1 = 1 ∧ doubles T.2 = 0).card = 96800 ∧
    (original.filter fun T => doubles T.1 = 2 ∧ doubles T.2 = 0).card = 145200 := by
  obtain ⟨nr,n₁,n₂⟩ := labelled_rows
  refine ⟨?_,?_,?_⟩
  · rw [original, Finset.product_eq_sprod, Finset.card_product, nr, labelled_columns]
  · rw [fibre 1, Finset.product_eq_sprod, Finset.card_product, n₁, labelled_columns]
  · rw [fibre 2, Finset.product_eq_sprod, Finset.card_product, n₂, labelled_columns]

end ConstantMasks
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

end
