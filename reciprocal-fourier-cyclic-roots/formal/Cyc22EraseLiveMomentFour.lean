module

public import Cyc22EraseLiveSigned

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (layer in_layer)

variable {q : ℂ} {X Y : Finset G}

/-- Vanishing of the combined second moments plus the squared total first moment. -/
@[expose] def RowMoment (P Q : Finset Key) : Prop :=
  squares Q + squares P + (keySum Q + keySum P)^2 = 0

theorem complementary (P : Finset Key) :
    keySum Pᶜ = -keySum P ∧ squares Pᶜ = -squares P := by
  have firstZero : (∑ x : Key, x) = 0 := by decide
  have lastZero : (∑ x : Key, x^2) = 0 := by decide
  have k : keySum P + keySum Pᶜ = 0 :=
    (Finset.sum_add_sum_compl P (fun x => x)).trans firstZero
  have s : squares P + squares Pᶜ = 0 :=
    (Finset.sum_add_sum_compl P (fun x => x^2)).trans lastZero
  constructor
  · calc
      _ = (keySum P + keySum Pᶜ) - keySum P := by ring
      _ = _ := by rw [k,zero_sub]
  · calc
      _ = (squares P + squares Pᶜ) - squares P := by ring
      _ = _ := by rw [s,zero_sub]

theorem bit_compl (X : Finset G) (b : Bool) :
    layer Xᶜ b = (layer X b)ᶜ := by
  ext x
  rw [in_layer,Finset.mem_compl,Finset.mem_compl,in_layer]

theorem physical_moment (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (row : (layer X true).card = 5) (col : (layer Y true).card = 4) :
    RowMoment (layer X true) (layer Xᶜ false) := by
  obtain ⟨cx,cy,_,h,w,line⟩ := src
  obtain ⟨W,D,hit⟩ := signed_contact hq cx cy line col
  have plus : (layer Xᶜ false).card = 5 :=
    ((size_eleven cx).2.2 true).trans row
  have minus : (layer Xᶜ true).card = 6 := by
    have total : (Xᶜ).card = (layer Xᶜ false).card + (layer Xᶜ true).card :=
      Split.other_bit Xᶜ false
    have eleven := (size_eleven cx).1
    rw [eleven,plus] at total
    exact Nat.add_left_cancel (show 5 + (layer Xᶜ true).card = 5 + 6 from total.symm)
  have e := hit.condition plus minus
  obtain ⟨sum,sq⟩ := complementary (layer X true)
  erw [bit_compl X true,sum,sq,sub_neg_eq_add,sub_neg_eq_add] at e
  exact e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
