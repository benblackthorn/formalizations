module

public import Cyc22TwelvePairCols
public import Cyc22TwelveSingles
public import Cyc22TwelvePattern

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace DoubleIndex
variable {V : Shore} (c : ColumnFrame V)

theorem slot_sign {x : K} (hx : x ∈ c.singles) (e : Fin 2) :
    x ∈ keys V e ↔ bit e = up (keySign V x) := by
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hx
  by_cases he : x ∈ keys V 0
  · have hn : x ∉ keys V 1 := fun h => c.odd_only hne h he
    rcases bits e with rfl | rfl <;> simp [keySign,he,hn,up_one,bit_zero,bit_one]; norm_num
  · have ho := (Finset.mem_union.mp hmem).resolve_left he
    rcases bits e with rfl | rfl <;>
      simp [keySign,he,ho,up_neg_one,bit_zero,bit_one]; norm_num

/-- Character rule for the signs of singly occurring column residues. -/
@[expose] def colour (b : Fin 2) : Prop :=
  ∀ x ∈ c.singles, up (keySign V x) = bit b * chi (x-c.u)

theorem centre_raw {w : K} (hw : w ≠ 0) :
    pattern (c.left w) (c.right w) (c.bias w) 0 ↔ ∃ b, colour c b := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  constructor
  · rintro ⟨_,s,hs,h⟩
    obtain ⟨b,hb⟩ := bit_surj (product_sign hs (chi_sign hw))
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨hxu,hxa,hxb⟩ := (c.on_single (x:=x)).mp hx
    have hx0 : c.toKey w x ≠ 0 := mul_ne_zero hw (sub_ne_zero.mpr hxu)
    have ha : c.toKey w x ≠ c.left w := fun e => hxa (c.to_inj hw e)
    have hk : c.toKey w x ≠ c.right w := fun e => hxb (c.to_inj hw e)
    have he := h (c.toKey w x) hx0 ha hk
    rw [c.bias_up,c.from_to hw,sub_zero,ColumnFrame.toKey,chi_times] at he
    rw [he,hb,mul_assoc]
  · rintro ⟨b,hb⟩
    refine ⟨Or.inl rfl,bit b * chi (w⁻¹),
      product_sign (signed_bit b) (chi_sign (inv_ne_zero hw)),?_⟩
    intro y h0 ha hk
    have hx := c.interior hw h0 ha hk
    rw [c.bias_up,hb _ hx,c.rescale hw,show c.toKey w c.u = 0 by simp [ColumnFrame.toKey],
      mul_assoc]

theorem colour_unique {b d : Fin 2} (hb : colour c b) (hd : colour c d) : b = d := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < c.singles.card by rw [c.singles_size]; decide)
  have hz := ((c.on_single (x:=x)).mp hx).1
  have hn : chi (x-c.u) ≠ 0 := by
    rcases chi_sign (sub_ne_zero.mpr hz) with h | h <;> rw [h] <;> simp
  exact bit_unique (mul_right_cancel₀ hn ((hb x hx).symm.trans (hd x hx)))

end DoubleIndex

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
