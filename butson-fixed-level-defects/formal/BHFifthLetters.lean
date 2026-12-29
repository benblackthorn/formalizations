module

public import BHFifthStatement
public import BHP12ClockFaithful

/-! The full 625-point action in the coordinates of the two synchronized clocks. -/

public section

namespace Butson.Fifth.Clocks

open DirectionLaw.Exceptional DirectionLaw.Exceptional.Clock DirectionLaw.Exceptional.Words
open DirectionLaw.Exceptional.Words.Sync DirectionLaw.Exceptional.PowerTrace


/-- Local actions on the two retained branches. -/
abbrev Pair := (F → F) × (F → F)

/-- Number of fixed frequencies of one local map, including zero. -/
@[expose] def count (x : F → F) : ℕ := ∑ d : F, if x d = d then 1 else 0

/-- Four copies of the first branch and one of the second, each at four heights. -/
@[expose] def score (x : Pair) : ℕ := 16 * count x.1 + 4 * count x.2

private def bend (a d : F) : F :=
  if a = 0 then 3*d else if a = 1 then 2*d else if a = 4 then Clock.neg d else d

private theorem conjugate (a w j d : F) :
    face a w j (bend a d) = bend a (if a = 3 then face 3 w j d else face 2 w j d) := by
  have e : ∀ a w d : F,
      depart a w (bend a d) = bend a (if a = 3 then depart 3 w d else depart 2 w d) ∧
      E a w (bend a d) = bend a (if a = 3 then E 3 w d else E 2 w d) := by decide
  by_cases h : j = 0
  · simpa only [face, ite_eq_left h] using (e a w d).1
  by_cases k : j = w
  · simpa only [face, ite_eq_right h, ite_eq_left k] using (e a w d).2
  simp only [face, ite_eq_right h, ite_eq_right k, ite_self]

private def chart : Slot → Slot
  | (a,j,h,d) => if h = 0 then (pi0 j a, j, 0, d) else place a j h (bend a d)

private theorem cover : Function.Surjective chart := by
  rintro ⟨t,l,h,d⟩
  by_cases hh : h = 0
  · subst h
    exact ⟨(pi0 l t,l,0,d), by simp only [chart, ite_true, pi0_invol]⟩
  have divide : ∀ l h : F, h ≠ 0 → ∃ j : F, j*h = l := by decide
  have undo : ∀ a d : F, ∃ u : F, bend a u = d := by decide
  obtain ⟨j,hj⟩ := divide l h hh
  by_cases e : j = 0
  · obtain ⟨u,hu⟩ := undo t (Ci t 1 d)
    refine ⟨(t,j,h,u), ?_⟩
    have add : ∀ b c : F, b + 0*c = b := by decide
    simp only [chart, ite_eq_right hh, place, hu, hj, ite_eq_left e, (slopes t 1 d (by decide)).1]
    rw [e, add]
  · obtain ⟨u,hu⟩ := undo (t-j*d) d
    exact ⟨(t-j*d,j,h,u), by simp only [chart, ite_eq_right hh, place, hu, hj,
      ite_eq_right e, sub_add_cancel]⟩

private noncomputable def coordinates : Slot ≃ Slot :=
  Equiv.ofBijective (oldSlot ∘ chart)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Function.Surjective.comp
      (show Function.Surjective oldSlot from fun x => ⟨newSlot x, (shifts x).1⟩) cover, rfl⟩)

private theorem moving (xs : List Letter) (a j h d : F) (hh : h ≠ 0) :
    run xs (place a j h (bend a d)) =
      place a (j - (record xs).travel) h (bend a (if a = 3 then
        ((record xs).body j).2 d else ((record xs).body j).1 d)) := by
  induction xs with
  | nil =>
    change place a j h (bend a d) = place a (j - 0) h (bend a (if a = 3 then d else d))
    rw [sub_zero, ite_self]
  | cons w xs ih =>
    simp only [run, ih, single _ _ _ _ _ w.property hh, conjugate]
    have travel : (record (w :: xs)).travel = (record xs).travel + w.val := rfl
    rw [travel, sub_add_eq_sub_sub]
    by_cases h3 : a = 3
    · simp only [ite_eq_left h3]; rfl
    · simp only [ite_eq_right h3]; rfl

private def update (g : G) : Slot → Slot
  | (a,j,h,d) =>
    if h = 0 then (a-g.travel*d,j,0,d)
    else (a,j-g.travel,h,if a = 3 then (g.body j).2 d else (g.body j).1 d)

private theorem action (xs : List Letter) (z : Slot) :
    oldRun xs (coordinates z) = coordinates (update (record xs) z) := by
  change oldRun xs (oldSlot (chart z)) = oldSlot (chart (update (record xs) z))
  rw [to_original]
  obtain ⟨a,j,h,d⟩ := z
  by_cases e : h = 0
  · subst h
    simp only [chart, update, ite_true, zero_height, pi0_invol]
  · simp only [chart, update, ite_eq_right e, moving _ _ _ _ _ e]


private theorem five (f : F → ℕ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [F, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  simp only [add_assoc]

private theorem stationary (g : G) (ht : g.travel = 0) (j : F) :
    (∑ a : F, ∑ h : F, ∑ d : F, if update g (a,j,h,d) = (a,j,h,d) then 1 else 0) =
      25 + score (g.body j) := by
  have t (a h : F) :
      (∑ d : F, if update g (a,j,h,d) = (a,j,h,d) then 1 else 0) =
        if h = 0 then 5 else if a = 3 then count (g.body j).2 else count (g.body j).1 := by
    have zero : ∀ v : F, 0 * v = 0 := by decide
    by_cases e : h = 0
    · subst h
      simp [update, ht, zero, F]
    · by_cases k : a = 3 <;> simp [update, ht, e, k, count]
  simp only [t]
  rw [five]
  norm_num [five, score]
  ring

private theorem drifting (g : G) (ht : g.travel ≠ 0) (a j : F) :
    (∑ h : F, ∑ d : F, if update g (a,j,h,d) = (a,j,h,d) then 1 else 0) = 1 := by
  have eq (h d : F) : update g (a,j,h,d) = (a,j,h,d) ↔ h = 0 ∧ d = 0 := by
    have nz : ∀ u : F, u ≠ 0 → ∀ v w : F, v - u*w = v ↔ w = 0 := by decide
    by_cases e : h = 0
    · subst h
      simp [update, nz _ ht]
    · simp [update, e, ht]
  simp only [eq]
  exact (by decide : (∑ h : F, ∑ d : F, if h = 0 ∧ d = 0 then 1 else 0 : ℕ) = 1)

/-- All moving records have 25 fixed modes. Stationary ones split by clock site. -/
theorem hit_count (xs : List Letter) :
    hits (oldRun xs) = if (record xs).travel = 0 then
      125 + ∑ j, score ((record xs).body j) else 25 := by
  calc
    hits (oldRun xs) = ∑ z : Slot, if oldRun xs z = z then 1 else 0 :=
      by simp only [Finset.sum_boole, Nat.cast_id, hits]
    _ = ∑ z : Slot, if update (record xs) z = z then 1 else 0 := by
      rw [← Equiv.sum_comp coordinates]
      simp only [action, Equiv.apply_eq_iff_eq]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      split
      next ht =>
        rw [Finset.sum_comm]
        simp only [stationary _ ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      next ht =>
        simp only [drifting _ ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

end Butson.Fifth.Clocks
