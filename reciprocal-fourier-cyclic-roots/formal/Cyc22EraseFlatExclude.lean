module

public import Cyc22EraseFlatMatch

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
open scoped BigOperators Classical
open Split (layer)

theorem centred {q : ℂ} (hq : IsPrimitiveRoot q 22) {R C : Finset G}
    (src : Live q R C) (wide : Wide R) (empty : EmptyRows R) (c : Columns C)
    (mean : (∑ x ∈ (show Finset K11 from layer R true), x) = 0) : False := by
  obtain ⟨two,z,o⟩ := hole_size src.2.1 c
  obtain ⟨l,m,ne,mask⟩ := Finset.card_eq_two.mp two
  have hl : l ∈ holes C := by simp [mask]
  have hm : m ∈ holes C := by simp [mask]
  obtain ⟨h,w,line⟩ := src.2.2.2
  have cross := minor hq empty c line hl hm
  have sq := centred_square hq wide.1 wide.2 mean ne cross
  have half := halves wide.1 wide.2 mean sq
  have sl := at_gap hq wide empty c line half hl
    (fun a => z (a ▸ hl)) (fun a => o (a ▸ hl))
  have sm := at_gap hq wide empty c line half hm
    (fun a => z (a ▸ hm)) (fun a => o (a ▸ hm))
  have same := collide hq cross sl sm
  have bad := left_line hq empty c line ne mask
  rw [← same, ← mul_add] at bad
  exact mul_ne_zero (frequency_ne hq wide.1 wide.2 (-l)) (left_centre hq empty line ne mask) bad

theorem impossible (q : ℂ) (hq : IsPrimitiveRoot q 22) (R C : Finset G)
    (src : Live q R C) (wide : Wide R) (empty : EmptyRows R) (c : Columns C) : False := by
  obtain ⟨a,moved,step,still,mean⟩ := centre hq src wide empty
  exact centred hq moved step still c mean

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo.Flat
end
