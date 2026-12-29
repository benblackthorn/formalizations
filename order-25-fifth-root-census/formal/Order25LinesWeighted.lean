module

public import Order25LinesBelts
import Order25LinesCycleSizes

/-! Parametrize weighted fixed row functions for doubling and reflection. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (W)

/-- Normalized functions satisfying w(s) = a w(p(s)). -/
abbrev Weighted (p : Perm5) (a : F) :=
  {w : W // ∀ s, a*w.val (p s) = w.val s}

/-- Identify fixed functions of the operator with solutions of its weighted permutation equation. -/
def weightRead (op : W → W) (p : Perm5) (a : F)
    (e : ∀ w s, (op w).val s = a*w.val (p s)) :
    FixedBy op ≃ Weighted p a where
  toFun z := ⟨z.val,fun s => (e z.val s).symm.trans
    (congrArg (fun w : W => w.val s) z.property)⟩
  invFun z := ⟨z.val,Subtype.ext (funext fun s => (e z.val s).trans (z.property s))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under doubling with nonzero weight, the value at one freely determines the function. -/
def twoWeight (a : F) (ha : a ≠ 0) : Weighted twice a ≃ F where
  toFun z := z.val.val 1
  invFun x :=
    ⟨⟨cells 0 x (a*(a*(a*x))) (a*x) (a*(a*x)),rfl⟩,by
      intro s
      rcases labels5 s with rfl|rfl|rfl|rfl|rfl
      · exact mul_zero a
      · exact (by decide : ∀ t y : F, t ≠ 0 → t*(t*(t*(t*y))) = y) a x ha
      · rfl
      · rfl
      · rfl⟩
  left_inv z := by
    have h0 : z.val.val 0 = 0 := z.val.property
    have h3 : a*z.val.val 1 = z.val.val 3 := z.property 3
    have h4 := (congrArg (fun y => a*y) h3).trans (z.property 4)
    have h2 := (congrArg (fun y => a*y) h4).trans (z.property 2)
    exact Subtype.ext (Subtype.ext (cells_ext h0.symm rfl h2 h3 h4))
  right_inv _ := rfl

/-- For reflection with weight ±1 the values at one and two determine all other values. -/
def mirrorWeight (a : F) (ha : a=1 ∨ a= -1) : Weighted mirror a ≃ F × F where
  toFun z := (z.val.val 1,z.val.val 2)
  invFun x :=
    ⟨⟨cells 0 x.1 x.2 (a*x.2) (a*x.1),rfl⟩,by
      have lap := (by decide : ∀ t : F, t=1 ∨ t= -1 → ∀ y : F, t*(t*y)=y) a ha
      intro s
      rcases labels5 s with rfl|rfl|rfl|rfl|rfl
      · exact mul_zero a
      · exact lap x.1
      · exact lap x.2
      · rfl
      · rfl⟩
  left_inv z := by
    have h0 : z.val.val 0 = 0 := z.val.property
    exact Subtype.ext (Subtype.ext (cells_ext h0.symm rfl rfl
      (z.property 3) (z.property 4)))
  right_inv _ := rfl

theorem mirrorWeight_size (a : F) (ha : a=1 ∨ a= -1) :
    Nat.card (Weighted mirror a) = 25 := by
  rw [Nat.card_congr (mirrorWeight a ha),size_prod,field_size]

theorem mirrorWeight_trivial (a : F) (ha : a=2 ∨ a=3) :
    Nat.card (Weighted mirror a) = 1 := by
  let e : Weighted mirror a ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨0,fun _ => mul_zero a⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      funext s
      have hs : a*z.val.val s = z.val.val (-s) := by
        have ht := z.property (-s)
        change a*z.val.val (-(-s)) = z.val.val (-s) at ht
        rwa [neg_neg] at ht
      have hh := (congrArg (fun y => a*y) hs).trans (z.property s)
      exact ((by decide : ∀ t y : F, t=2 ∨ t=3 → t*(t*y)=y → y=0) a _ ha hh).symm
    right_inv := by intro x; cases x; rfl }
  exact (Nat.card_congr e).trans
    (Nat.card_eq_fintype_card.trans (by decide : Fintype.card Unit = 1))

end LegendrePairs.Order25.Lines.Orbit.Tame
