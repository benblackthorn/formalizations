module

public import Order25LinesCycles
import Mathlib.Algebra.Field.ZMod

/-! Compute the sizes of the scalar, four-cycle and paired-cycle factors. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (W)

theorem field_size : Nat.card F = 5 :=
  Nat.card_eq_fintype_card.trans (ZMod.card 5)

theorem axes_size : Nat.card W = 625 := by
  let e : W ≃ F × F × F × F := {
    toFun := fun w => (w.val 1,w.val 2,w.val 3,w.val 4)
    invFun := fun t => ⟨cells 0 t.1 t.2.1 t.2.2.1 t.2.2.2,rfl⟩
    left_inv := by
      intro w
      have h : w.val 0 = 0 := w.property
      apply Subtype.ext
      exact cells_ext h.symm rfl rfl rfl rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,size_prod,size_prod,size_prod,field_size]

theorem full_card {A : Type} (f : A → A) (h : ∀ x, f x = x) :
    Nat.card (FixedBy f) = Nat.card A :=
  Nat.card_congr {
    toFun := fun t => t.val
    invFun := fun x => ⟨x,h x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem just_one {A : Type} (f : A → A) (z : A) (hz : f z = z)
    (h : ∀ x, f x = x → x=z) : Nat.card (FixedBy f) = 1 := by
  let e : FixedBy f ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨z,hz⟩
    left_inv := fun t => Subtype.ext (h t.val t.property).symm
    right_inv := by intro x; cases x; rfl }
  exact (Nat.card_congr e).trans
    (Nat.card_eq_fintype_card.trans (by decide : Fintype.card Unit = 1))

theorem scalar_card (a : F) :
    Nat.card (FixedBy (fun x => a*x)) = if a=1 then 5 else 1 := by
  by_cases h : a = 1
  · subst a
    rw [ite_eq_left rfl]
    exact (full_card (fun x : F => 1*x) (fun x => one_mul x)).trans field_size
  · rw [ite_eq_right h]
    apply just_one _ 0 (mul_zero a)
    intro x e
    by_contra hn
    exact h (mul_right_cancel₀ hn (e.trans (one_mul _).symm))

theorem quartet_size {A : Type} [Fintype A] (q : F) (hq : q = 2 ∨ q = 3)
    (f : F → A → A) (lap : ∀ x, f 1 (f q (f (q*q) (f (q*(q*q)) x))) = x) :
    Nat.card (Stride q f) = Nat.card (FixedBy (f 0)) * Nat.card A := by
  rcases hq with rfl|rfl
  · exact (Nat.card_congr (twoRead f lap)).trans (size_prod _ _)
  · exact (Nat.card_congr (threeRead f lap)).trans (size_prod _ _)

theorem paired_size {A : Type} [Fintype A] (f : F → A → A) :
    Nat.card (Stride (-1) f) =
      Nat.card (FixedBy (f 0)) * (Nat.card (PairAt f 1) * Nat.card (PairAt f 2)) := by
  rw [Nat.card_congr (pairsRead f),size_prod,size_prod]

end LegendrePairs.Order25.Lines.Orbit.Tame
