module

public import Mathlib.Data.Set.Finite.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

/-- A finite list of labels from a two-sided unique matching. No equality of
cardinalities or independent enumeration is used as a premise. -/
theorem matched_finset {X Y : Type*} [Finite Y]
    (W : Set X) (J : Y → Prop) (R : X → Y → Prop)
    (ha : ∀ x ∈ W, ∃ y : Subtype J, R x y.val)
    (hb : ∀ y, J y → ∃ x ∈ W, R x y)
    (hx : ∀ x x' y, R x y → R x' y → x = x')
    (hy : ∀ x y y', R x y → R x y' → y = y') :
    ∃ Z : Finset X, (∀ x, x ∈ Z ↔ x ∈ W) ∧
      ∃ e : Z ≃ Subtype J, ∀ x, R x.val (e x).val := by
  classical
  choose f hf using fun x : W => ha x.val x.property
  have hbij : Function.Bijective f := by
    constructor
    · intro x x' he
      apply Subtype.ext
      have h := hf x
      rw [he] at h
      exact hx _ _ _ h (hf x')
    · intro y
      obtain ⟨x, h, hxy⟩ := hb y.val y.property
      exact ⟨⟨x, h⟩, Subtype.ext (hy x _ _ (hf ⟨x, h⟩) hxy)⟩
  let e := Equiv.ofBijective f hbij
  have hW : W.Finite := Set.finite_coe_iff.mp (Finite.of_injective f hbij.1)
  let a : ↥(hW.toFinset) ≃ W :=
    { toFun := fun x => ⟨x.val, hW.mem_toFinset.mp x.property⟩
      invFun := fun x => ⟨x.val, hW.mem_toFinset.mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨hW.toFinset, fun _ => hW.mem_toFinset, a.trans e, fun x => hf (a x)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
