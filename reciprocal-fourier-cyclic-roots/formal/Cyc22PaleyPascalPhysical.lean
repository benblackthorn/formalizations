module

public import Cyc22PaleyPascalLift
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.C22PrimeNewton (Covered table_image table_one)

theorem guard_raw {β : Type} [Fintype β] {v l : β → ℕ} {a b : ℕ} {P N : Keys}
    {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (x y : ℕ → ℕ) (hx : Function.Injective (fun i : Fin a => w ^ x i.val))
    (hy : Function.Injective (fun i : Fin b => w ^ y i.val))
    (ha : a ≤ 11) (hb : b ≤ 11) (hp : Covered v l P 0) (hn : Covered v l N 1)
    (hg : PascalGuard a b P N) :
    (raw a b (fun i => w ^ x i) (fun i => w ^ y i) v (fun j => (-1)^l j)).rank = a+b := by
  have hi := guard_pascal ha hb hp hn hg
  rw [← table_one a b x y] at hi
  have h := rectangular_pascal_lift hw _ hi
  rw [table_image,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  rw [block_rank _ _ _ _ _ _ hx hy]
  exact h

theorem guard_physical (q : C22ProjectiveRoot) (U V : Shore)
    (hg : ∀ a b, a+b = U.card → max a b = majority U →
      PascalGuard a b (keys V 0) (keys V 1)) :
    (c22OrderedFourierMinor q U V).rank = U.card := by
  let S := splitMask (p := 11) U
  let w := c22ActualCRTPrimeRoot q
  have hw : IsPrimitiveRoot w 11 := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  have he : Function.Injective (fun i : Fin S.a => w ^ S.x i.val) := by
    unfold Split.x
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.a => S.e (Sum.inl i)) ?_ ?_
    · exact fun _ _ h => Sum.inl.inj (S.e.injective h)
    · intro i j
      rw [S.even,S.even]
  have ho : Function.Injective (fun i : Fin S.b => w ^ S.y i.val) := by
    unfold Split.y
    refine residue_injective (p := 11) (t := 5) (U := U) hw rfl
      (fun i : Fin S.b => S.e (Sum.inr i)) ?_ ?_
    · exact fun _ _ h => Sum.inr.inj (S.e.injective h)
    · intro i j
      rw [S.odd,S.odd]
  have hm := split_majority S
  have hk := key_majority U
  have h₀ := key_bound (keys U 0)
  have h₁ := key_bound (keys U 1)
  have h := guard_raw hw S.x S.y he ho (by omega) (by omega)
    (split_covered V 0) (split_covered V 1) (hg _ _ S.card hm)
  rw [S.raw_eq hw.pow_eq_one,Matrix.rank_submatrix,split_to_original q,S.card] at h
  exact h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
