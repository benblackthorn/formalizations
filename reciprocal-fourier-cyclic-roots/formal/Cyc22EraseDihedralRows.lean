module

public import Cyc22ErasePinRead
public import Cyc22EraseOriginalTotal

public section

/- Same-q signed transport on the actual ordered A,V addresses. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
open scoped Classical
open RadialBlock

attribute [local irreducible] roster

variable {q : ℂ} {A V : Finset G} {h w z y : G → ℂ}

/-- Reciprocal product equations on A and the complement of V. -/
@[expose] def Heavy (q : ℂ) (A V : Finset G) (h z : G → ℂ) : Prop :=
  (∀ i ∈ A, h i * wave q z i = 1) ∧
  (∀ j ∈ Vᶜ, wave q h j * z j = 1)

theorem pin_heavy (line : Lines q A V h w) {L : ↥V} {p : ↥V → ℂ}
    (pin : Pin.Pinned q A V h L p) : Heavy q A V h (RadialBlock.fill q V h p) :=
  ⟨pin.2,forced line.2.2.1 p⟩

theorem rows_iff (hq : IsPrimitiveRoot q 22) (live : Live q A V) :
    Radial q A V ↔ ∃ h w z, Lines q A V h w ∧ Heavy q A V h z ∧
      Pin.value q A V w z ≠ 0 := by
  let k : ↥(roster q) := ⟨(A,V),(member q A V).mpr live⟩
  have r : Radial q A V ↔ ∃ h w, ∃ p : ↥V → ℂ, Test q A V h w p :=
    reduce_radial hq k
  rw [r]
  constructor
  · rintro ⟨h,w,p,line,one,nz⟩
    exact ⟨h,w,RadialBlock.fill q V h p,line,⟨one,forced line.2.2.1 p⟩,nz⟩
  · rintro ⟨h,w,z,line,e,nz⟩
    refine ⟨h,w,fun j => z j.val,?_⟩
    unfold Test
    rw [extract line.2.2.1 z e.2]
    exact ⟨line,e.1,nz⟩

theorem at_rows (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (line : Lines q A V h w) : Live q A V :=
  ⟨ca,cv,Split.exact_ten hq ca cv line.2.1 line.2.2.2,h,w,line⟩

theorem nonempty {S : Finset G} (hs : S.card = 11) : Nonempty (↥S) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide)
  exact ⟨⟨i,hi⟩⟩

theorem solution (hq : IsPrimitiveRoot q 22) (ca : A.card = 11) (cv : V.card = 11)
    (line : Lines q A V h w) : ∃ z, Heavy q A V h z := by
  obtain ⟨I⟩ := nonempty ca
  obtain ⟨L⟩ := nonempty cv
  have rk := (at_rows hq ca cv line).2.2.1
  obtain ⟨p,hp,_⟩ := Pin.solve ca cv rk line I L
  exact ⟨RadialBlock.fill q V h p,pin_heavy line hp⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
end
