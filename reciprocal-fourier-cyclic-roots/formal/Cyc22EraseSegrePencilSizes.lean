module

public import Cyc22EraseSegrePencilZero
public import RFT21KoszulLastInterface

public section

/- The same 66 physical rows, plus the one parameter when taking a fibre. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical

variable {q : ℂ}

/-- Bijection between the origin plus off-origin indices and the full grid. -/
@[expose] def withAnchor : Unit ⊕ Off ≃ G where
  toFun := Sum.elim (fun _ => 0) (fun i => i.val)
  invFun i := if h : i = 0 then .inl () else .inr ⟨i,h⟩
  left_inv := by
    intro i
    rcases i with u | i
    · cases u
      simp
    · simp [i.property]
  right_inv := by
    intro i
    by_cases h : i = 0 <;> simp [h]

theorem sizes : Fintype.card Axis = 67 ∧ Fintype.card Edge = 66 := by
  have sites : Fintype.card G = 22 := ZMod.card 22
  have one : Fintype.card Unit = 1 := by simp
  have hd : 1 + Fintype.card Off = 1 + 21 := by
    simpa only [Fintype.card_sum,one,sites] using
      Fintype.card_congr withAnchor
  have ho : Fintype.card Off = 21 := Nat.add_left_cancel hd
  change Fintype.card (Unit ⊕ G ⊕ G ⊕ G) = 67 ∧
    Fintype.card (Unit ⊕ G ⊕ G ⊕ Off) = 66
  simp only [Fintype.card_sum,one,sites,ho]
  exact ⟨trivial,trivial⟩

open
  Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Koszul in
theorem last_parameter (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) :
    Function.Injective (fun z : Family q => embedRaw q param * z) := by
  apply last_map (equation q) param
  · rw [sizes.1,sizes.2]
  · apply finite_zero hq rad k₀
    · intro i
      apply (enlarge_iff _ _ _).mpr
      refine ⟨0,?_⟩
      rw [mul_zero,sub_zero]
      exact Ideal.subset_span ⟨i,rfl⟩
    · apply (enlarge_iff _ _ _).mpr
      refine ⟨1,?_⟩
      rw [mul_one,sub_self]
      exact Submodule.zero_mem _

theorem param_regular (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) : RegularAt (embedRaw q param) := by
  intro z e
  apply last_parameter hq rad k₀
  exact e.trans (mul_zero _).symm

end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
