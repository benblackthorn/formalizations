module

public import Cyc22FixturePhysicalStats

public section

/- Pointwise comparison with parity layers and repeated ZMod 11 keys;
no theorem on the number of masks is used. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Sites whose representatives have the specified parity bit. -/
@[expose] def bitPart (w : Shore) (b : ℕ) : Shore := w.filter fun x => x.val%2=b
/-- Residue of a cyclic site label modulo eleven. -/
@[expose] def residue (x : G) : ZMod 11 := x.val
/-- Residues present in one parity part of a shore. -/
@[expose] def keySet (w : Shore) (b : ℕ) : Finset (ZMod 11) := (bitPart w b).image residue
/-- Size of the larger physical parity part. -/
@[expose] def labelMajority (w : Shore) : ℕ := max (bitPart w 0).card (bitPart w 1).card
/-- Number of residues present on both physical parities. -/
@[expose] def labelDoubles (w : Shore) : ℕ := (keySet w 0 ∩ keySet w 1).card

private def restore (b : ℕ) (j : ZMod 11) : G := 12*(j.val : G)+11*(b : G)
private def twice (j : ZMod 11) : G := 2*(j.val : G)

private theorem restore_residue :
    ∀ x : G, restore (x.val%2) (residue x) = x := by decide

private theorem twice_residue : ∀ x : G, twice (residue x) = 2*x := by decide

theorem key_count (w : Shore) (b : ℕ) : (keySet w b).card = (bitPart w b).card := by
  have back : (keySet w b).image (restore b) = bitPart w b := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
      have t := (Finset.mem_filter.mp hy).2
      have idy := restore_residue y
      rw [t] at idy
      rw [idy]
      exact hy
    · intro hx
      have id := restore_residue x
      rw [(Finset.mem_filter.mp hx).2] at id
      exact Finset.mem_image.mpr ⟨residue x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,id⟩
  apply Nat.le_antisymm
  · exact Finset.card_image_le
  · calc
      _ = ((keySet w b).image (restore b)).card := congrArg Finset.card back.symm
      _ ≤ _ := Finset.card_image_le

private theorem part_union (w : Shore) : bitPart w 0 ∪ bitPart w 1 = w := by
  ext x
  simp only [Finset.mem_union,bitPart,Finset.mem_filter]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  · intro h
    have alt : x.val%2=0 ∨ x.val%2=1 := by omega
    exact alt.imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)

theorem width (w : Shore) : (bitPart w 0).card + (bitPart w 1).card = w.card := by
  have sep : Disjoint (bitPart w 0) (bitPart w 1) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    have he := (Finset.mem_filter.mp h).2
    have ho := (Finset.mem_filter.mp g).2
    exact (by decide : (0:ℕ) ≠ 1) (he.symm.trans ho)
  rw [← Finset.card_union_of_disjoint sep, part_union]

theorem labelDoubles_eq (w : Shore) : labelDoubles w = overlaps w := by
  have counted := Finset.card_union_add_card_inter (keySet w 0) (keySet w 1)
  have all : keySet w 0 ∪ keySet w 1 = w.image residue := by
    unfold keySet
    rw [← Finset.image_union,part_union]
  simp only [all,key_count,width] at counted
  have eq : (w.image residue).image twice = w.image (fun x => 2*x) := by
    rw [Finset.image_image]
    exact congrArg (fun f : G → G => w.image f) (funext twice_residue)
  have unique : ∀ i j, twice i=twice j → i=j := by decide
  have two : Function.Injective twice := fun {i j} => unique i j
  unfold labelDoubles overlaps
  rw [← eq,Finset.card_image_of_injective _ two]
  omega

theorem labelMajority_eq (w : Shore) : labelMajority w = longSize w := by
  have even : bitPart w 0 = w.filter (fun x => 11*x=0) := by
    ext x
    simp only [bitPart,Finset.mem_filter,(parity_key x).1]
  have odd : bitPart w 1 = w.filter (fun x => 11*x=11) := by
    ext x
    simp only [bitPart,Finset.mem_filter,(parity_key x).2]
  unfold labelMajority longSize layerSize
  rw [even,odd]

end Cyc22.Eleven.Fixture.Transport.Cover
end
