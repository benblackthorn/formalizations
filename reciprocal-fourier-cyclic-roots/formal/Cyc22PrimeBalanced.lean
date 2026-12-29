module

public import Cyc22PrimePascal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

variable {β : Type*} {a b : ℕ} {D E : Finset F} {v l : β → ℕ}

/-- Coverage of each selected residue by a column with the prescribed label. -/
abbrev Covered (v l : β → ℕ) (D : Finset F) (t : ℕ) : Prop :=
  ∀ r ∈ D, ∃ j : β, v j = r.val ∧ l j = t

theorem pascal_independent
    (hs : a+b = D.card + E.card) (hm : max a b = max D.card E.card)
    (hD : Covered v l D 0) (hE : Covered v l E 1) :
    LinearIndependent F (pascal a b v l).row := by
  have hd : D.card ≤ 11 := by simpa only [F,ZMod.card] using D.card_le_univ
  have he : E.card ≤ 11 := by simpa only [F,ZMod.card] using E.card_le_univ
  have ha : a ≤ 11 := by omega
  have hb : b ≤ 11 := by omega
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let x (i : Fin a) := f (Sum.inl i)
  let y (i : Fin b) := f (Sum.inr i)
  have eqn (j : β) :
      (interp x).eval (v j : F) + (interp y).eval (v j : F) * (-1)^l j = 0 := by
    have h := congrFun hf j
    rw [Finset.sum_apply,Fintype.sum_sum_type] at h
    rw [interp_value ha,interp_value hb,Finset.sum_mul]
    change (∑ i : Fin a, x i * ((v j).choose i.val : F)) +
      (∑ i : Fin b, y i * (((v j).choose i.val : F) * (-1)^l j)) = 0 at h
    simpa only [mul_assoc] using h
  have hp (r : F) (hr : r ∈ D) : (interp x).eval r + (interp y).eval r = 0 := by
    obtain ⟨j,hj,ht⟩ := hD r hr
    simpa only [hj,ZMod.natCast_zmod_val,ht,pow_zero,mul_one] using eqn j
  have hn (r : F) (hr : r ∈ E) : (interp x).eval r - (interp y).eval r = 0 := by
    obtain ⟨j,hj,ht⟩ := hE r hr
    simpa only [hj,ZMod.natCast_zmod_val,ht,pow_one,mul_neg_one,sub_eq_add_neg] using eqn j
  obtain ⟨h₁,h₂⟩ := split_polys (interp_degree x) (interp_degree y) hs hm hp hn
  intro i
  cases i with
  | inl i => exact congrFun (interp_zero ha h₁) i
  | inr i => exact congrFun (interp_zero hb h₂) i

theorem balanced_raw [Fintype β] {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (x y : ℕ → ℕ) (hx : Function.Injective (fun i : Fin a => w ^ x i.val))
    (hy : Function.Injective (fun i : Fin b => w ^ y i.val))
    (hs : a+b = D.card + E.card) (hm : max a b = max D.card E.card)
    (hc : Fintype.card β = a+b) (hD : Covered v l D 0) (hE : Covered v l E 1) :
    (raw a b (fun i => w ^ x i) (fun i => w ^ y i) v (fun j => (-1)^l j)).rank = a+b := by
  have hc' : Fintype.card (Fin a ⊕ Fin b) = a+b := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hi := pascal_independent hs hm hD hE
  rw [← table_one a b x y] at hi
  have h := lift_rows hw _ (hc'.trans hc.symm) hi
  rw [table_image,hc'] at h
  rw [block_rank _ _ _ _ _ _ hx hy]
  exact h

end

end Legendre.Kary.Signed.C22PrimeNewton
