module

public import Cyc22Shared93SignedMask
public import Cyc22Shared93MatrixReadback
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

public section

open scoped BigOperators Classical

namespace Cyc22.GapThree

open Shared93 Shared93.Dual Shared93.Orbit

/-- The explicit sorted A cut; m<n will be 7,10 or 8,11.
Both size budgets have the larger width n on the right.
Tie ownership is the physical false bit, not a free extra sign. -/
@[expose] def aperture (m n : ℕ) (L H : Shore) : Prop :=
  L.card = m ∧ H.card = n ∧
  ∃ (l f : Bool) (X Y M N : Finset Key),
    presents L l X Y ∧ presents H f M N ∧
    Y.card ≤ X.card ∧ N.card ≤ M.card ∧
    (Y.card = X.card → l = false) ∧ (N.card = M.card → f = false) ∧
    X.card + (M ∩ N).card ≤ n ∧ M.card + (X ∩ Y).card ≤ n ∧
    M.card < X.card ∧ (M ∩ N).card < Y.card

/-- Pairs of indices satisfying the specified aperture condition. -/
noncomputable def admitted (m n : ℕ) : Finset Cell :=
  Finset.univ.filter fun p => aperture m n p.1 p.2

theorem admitted_iff {m n : ℕ} {p : Cell} : p ∈ admitted m n ↔ aperture m n p.1 p.2 := by
  simp only [admitted, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Union of a pair family with its coordinate reversal. -/
@[expose] def paired (S : Finset Cell) : Finset Cell := S ∪ S.image Prod.swap

theorem swap_mem (p : Cell) (S : Finset Cell) : p ∈ S.image Prod.swap ↔ p.swap ∈ S := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact hv
  · exact fun h => Finset.mem_image.mpr ⟨p.swap,h,rfl⟩

theorem transpose_sum (q : ℂ) (S : Finset Cell) :
    (∑ p ∈ S.image Prod.swap, Orbit.signed q p) = ∑ p ∈ S, Orbit.signed q p := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    rintro ⟨L,H⟩ _
    have tr : block q H L = (block q L H).transpose := by
      ext i j
      change q ^ (i.val.val * j.val.val) = q ^ (j.val.val * i.val.val)
      rw [Nat.mul_comm]
    simp only [Orbit.signed_eq,Prod.swap,tr,Matrix.rank_transpose,
      Nat.add_comm H.card L.card,min_comm H.card L.card]
  · exact fun _ _ _ _ h => congrArg Prod.swap h

end Cyc22.GapThree
