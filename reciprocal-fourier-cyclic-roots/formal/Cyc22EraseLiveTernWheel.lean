module

public import Cyc22EraseLiveTernSeats

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (paired)

variable {X : Finset G}

/-- Keys left after deleting one and ten. -/
abbrev rim : Finset Key := {0,2,3,4,5,6,7,8,9}

/-- Four representative six-key bands. -/
@[expose] def band : Fin 4 → Finset Key
  | 0 => {0,3,4,5,7,9}
  | 1 => {0,2,3,4,6,9}
  | 2 => {2,3,5,6,7,9}
  | _ => {3,4,6,7,8,9}

/-- Pointwise negation of a subset of the layer field. -/
@[expose] def mirror (U : Finset Key) := U.image (fun x => -x)

theorem at_mirror (U : Finset Key) (x : Key) : -x ∈ mirror U ↔ x ∈ U := by
  rw [mirror,Finset.mem_image]
  constructor
  · rintro ⟨y,h,e⟩
    have eq : y = x := by simpa using congrArg Neg.neg e
    rwa [← eq]
  · intro h
    exact ⟨x,h,rfl⟩

theorem pad (U : Finset Key) (a : 1 ∉ U) (b : 10 ∉ U) :
    keySum (beside U) = keySum U ∧ squares (beside U) = 2+squares U := by
  have gap : 1 ∉ insert 10 U := by simp [a,show (1:Key) ≠ 10 by decide]
  simp only [keySum, squares, beside, Finset.sum_insert gap, Finset.sum_insert b]
  rw [← add_assoc,show (1 : Key)+10 = 0 by decide,zero_add,
    ← add_assoc,show (1 : Key)^2+10^2 = 2 by decide]
  exact ⟨rfl,rfl⟩

theorem wheel_moment (a : Aligned X) : 4+squares (wheel X)+(keySum (wheel X))^2 = 0 := by
  have test := a.constraint
  have p := skip_mid a.middle (x := 1) (by simp [mid])
  have q := skip_mid a.middle (x := 10) (by simp [mid])
  obtain ⟨l,r⟩ := partitions a.middle
  obtain ⟨e,f⟩ := pad _ p.1 q.1
  obtain ⟨g,h⟩ := pad _ p.2 q.2
  rw [l,r,RowMoment,e,f,g,h] at test
  have k : keySum (wheel X) = keySum (Split.paired X)+keySum (Split.paired Xᶜ) := by
    unfold keySum wheel
    erw [Finset.sum_union (apart X)]
    rfl
  have s : squares (wheel X) = squares (Split.paired X)+squares (Split.paired Xᶜ) := by
    unfold squares wheel
    erw [Finset.sum_union (apart X)]
    rfl
  rw [k,s]
  calc
    _ = (2+squares (Split.paired Xᶜ)) + (2+squares (Split.paired X)) +
        (keySum (Split.paired Xᶜ) + keySum (Split.paired X))^2 := by ring
    _ = _ := test

/-- Band classification up to negation under the quadratic moment equation. -/
abbrev OnWheel (U : Finset Key) : Prop :=
  4 + squares U + (keySum U)^2 = 0 → ∃ i, U = band i ∨ U = mirror (band i)

theorem wheel_choice (cx : X.card = 11) (a : Aligned X) :
    ∃ i, wheel X = band i ∨ wheel X = mirror (band i) := by
  have check : ∀ U : ↥(rim.powersetCard 6), OnWheel U.val := by decide +kernel
  have fits : wheel X ⊆ rim := by
    intro x hx
    have full : ∀ t : Key, t ∉ mid → t ∈ rim := by decide
    refine full x ?_
    intro bad
    have cut := skip_mid a.middle bad
    exact (Finset.mem_union.mp hx).elim cut.1 cut.2
  exact check ⟨_,Finset.mem_powersetCard.mpr ⟨fits,wheel_card cx a.three⟩⟩ (wheel_moment a)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
