module

public import Order25SpectrumMaximum
import Mathlib.SetTheory.Cardinal.Finite

public section

/- Actual quotients of each scoped physical relation. No freeness, class count
   or cardinality of the full carrier is supplied. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open SixTables (member)

theorem wide_reverse {A B : EMatrix} (h : Spectra.join A B) : Spectra.join B A := by
  rcases h with h|h
  · exact Or.inl (compare_reverse h)
  · exact Or.inr (compare_reverse (compare_flip h))

theorem wide_join {A B C : EMatrix} (h : Spectra.join A B) (g : Spectra.join B C) :
    Spectra.join A C := by
  rcases g with g|g
  · rcases h with h|h
    · exact Or.inl (compare_join h g)
    · exact Or.inr (compare_join h g)
  · rcases h with h|h
    · exact Or.inr (compare_join (compare_flip h) g)
    · exact Or.inl (compare_join (compare_flip h) g)

theorem wide_index (i j : Fin 6) : Spectra.join (member i) (member j) ↔ Spectra.merge i j :=
  (indices i j).2

theorem count_by (P : EMatrix → Prop) (R : EMatrix → EMatrix → Prop)
    (reverse : ∀ {A B}, R A B → R B A)
    (compose : ∀ {A B C}, R A B → R B C → R A C)
    {n : ℕ} (s : Fin n → EMatrix) (valid : ∀ i, P (s i))
    (hit : ∀ A, P A → ∃ i, R A (s i))
    (separate : ∀ i j, R (s i) (s j) → i=j) : Spectra.count P R = n := by
  let X := {A : EMatrix // P A}
  let f : X → Fin n := fun x => Classical.choose (hit x.val x.property)
  let q : X → X → Prop := fun x y => R x.val y.val
  let put : Fin n → X := fun i => ⟨s i,valid i⟩
  have ok (x : X) : R x.val (s (f x)) := Classical.choose_spec (hit x.val x.property)
  have same (x y : X) (h : q x y) : f x=f y :=
    separate _ _ (compose (reverse (ok x)) (compose h (ok y)))
  let e : Quot q ≃ Fin n :=
    { toFun := Quot.lift f same
      invFun i := Quot.mk q (put i)
      left_inv := by
        intro u
        induction u using Quot.ind with
        | _ x =>
          change Quot.mk q (put (f x)) = Quot.mk q x
          exact Quot.sound (reverse (ok x))
      right_inv i := (separate i (f (put i)) (ok (put i))).symm }
  change Nat.card (Quot q) = n
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
