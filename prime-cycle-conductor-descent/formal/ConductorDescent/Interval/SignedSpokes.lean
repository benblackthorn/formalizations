module

public import ConductorDescent.Interval.SignedMarks

/-!
# Lines including the singleton

At a direction without a mixed edge, all available products lie on
lines from pairs of blocks of the same length or from one block
and the singleton.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Layout

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {h : ℂ} {i : Fin 3}

variable (L : Layout k A)

/-- Lines contributed by an ordinary block and the singleton. -/
@[expose]
noncomputable def spokes (r : ℕ) (h : ℂ) : Finset ℂ :=
  ((L.marks h).filter fun e => L.s = 1 ∧ sizes L.p L.q e.1 = r).image (L.tip r)

/-- All the permitted rth powers away from mixed edges. -/
@[expose]
noncomputable def beams (r : ℕ) (h : ℂ) : Finset ℂ :=
  L.rails 35 r h ∪ L.spokes r h

theorem spoke_bound (good : NontrivialRatio h) (r : ℕ) :
    (L.spokes r h).card ≤
      if L.s = 1 then (if L.p = r then 2 else 0) + (if L.q = r then 1 else 0) else 0 := by
  apply card_image_le.trans
  let I := (univ : Finset (Fin 3)).filter fun i => L.s = 1 ∧ sizes L.p L.q i = r
  have bound : ((L.marks h).filter fun e => L.s = 1 ∧ sizes L.p L.q e.1 = r).card ≤ I.card :=
    card_le_card_of_injOn Prod.fst (fun _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩)
      ((L.marks_inj good).mono (filter_subset _ _))
  apply bound.trans
  unfold I
  rw [card_filter,Fin.sum_univ_three]
  change (if L.s = 1 ∧ L.p = r then 1 else 0) + (if L.s = 1 ∧ L.p = r then 1 else 0) +
    (if L.s = 1 ∧ L.q = r then 1 else 0) ≤ _
  split_ifs <;> omega

theorem beam_bound (hk : 0 < k) (good : NontrivialRatio h) (r : ℕ) :
    (L.beams r h).card ≤
      (if L.p = r then if L.q = r then 2 else 1 else 0) +
      (if L.s = 1 then (if L.p = r then 2 else 0) + (if L.q = r then 1 else 0) else 0) :=
  (card_union_le _ _).trans (Nat.add_le_add
    (L.rails_bound.trans (L.same_bound hk good r)) (L.spoke_bound good r))

theorem beam_four (hk : 0 < k) (good : NontrivialRatio h) (r : ℕ) :
    (L.beams r h).card ≤ 4 := by
  apply (card_union_le _ _).trans
  apply le_trans _ (L.four hk good)
  exact Nat.add_le_add (L.rails_bound.trans (card_filter_le _ _))
    (card_image_le.trans (card_filter_le _ _))

theorem beam_sizes (hk : 0 < k) (good : NontrivialRatio h) :
    (Fintype.card G = 16 ∧ (L.beams 5 h).card ≤ 1 + 3 * L.s ∧ (L.beams 7 h).card = 0) ∨
    (Fintype.card G = 18 ∧ (L.beams 5 h).card ≤ 3 * L.s ∧ (L.beams 7 h).card ≤ 1) := by
  have a := L.beam_bound hk good 5
  have b := L.beam_bound hk good 7
  have c := L.beam_four hk good 5
  rcases L.shape with ⟨n,p,⟨q,s⟩|⟨q,s⟩⟩|⟨n,⟨p,q,s⟩|⟨p,q,s⟩⟩ <;>
    rw [p,q,s] at a b <;> norm_num only [ite_true,ite_false] at a b <;> omega

theorem marked {x : G} (hx : L.site x = none) : L.s = 1 := by
  have h := card_pos.mpr (show (univ.filter fun y => L.site y = none).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
  rw [L.single] at h
  have := L.shape.one
  omega

end ConductorDescent.Interval.SignedEven.Layout
