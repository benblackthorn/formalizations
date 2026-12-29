module

public import BHFifthOrbit

/-! Cut each nonzero-height orbit at block zero. The zero-height part
contributes 25 singletons and twenty translated lines for every profile. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer
open DirectionLaw.Exceptional.PowerTrace
open BHT11FifthGap (Base)
local notation "Z" => ZMod 5

noncomputable section

/-- Nonzero heights, or nonzero frequencies on the flat part. -/
abbrev NZ := {d : Z // d ≠ 0}

/-- Embed a section of fixed height back into the physical address space. -/
@[expose] def atZero (h : Z) (x : Base) : Address := (x.1,0,h,x.2)

/-- Representatives on a single nonzero-height section. -/
structure Section (S : Actions) (h : Z) (I : Type) where
  /-- Root pair of each orbit. -/
  point : I → Base
  /-- Every pair on this section reaches a root. -/
  cover : ∀ x, ∃ i, Reach S (atZero h x) (atZero h (point i))
  /-- These orbits are distinct even if the connecting word can leave the section. -/
  apart : ∀ i j, Reach S (atZero h (point i)) (atZero h (point j)) → i = j

/-- One flat representative for each individual zero mode or nonzero translation line. -/
abbrev Flat := Z × (Z ⊕ NZ)

private def flat : Flat → Address
  | (l,.inl t) => (t,l,0,0)
  | (l,.inr d) => (0,l,0,d.val)

private theorem flat_step (π : Family 5) (u : Zˣ) (t l d : Z) :
    act π u (t,l,0,d) = ((π l).symm (π l t - u.inv*d),l,0,d) := by
  simp only [act, Modes.sendT, Modes.sendL, Modes.sendD,
    mul_zero, sub_zero, Equiv.apply_symm_apply, sub_sub_cancel, ← mul_assoc, u.val_inv, one_mul]

private theorem flat_iterate (π : Family 5) (n : ℕ) (t l d : Z) :
    (turn π)^[n] (t,l,0,d) = ((π l).symm (π l t - (n : Z)*d),l,0,d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, turn_rule]
    simp only [sub_zero, Equiv.apply_symm_apply, sub_sub_cancel, Nat.cast_succ]
    rw [add_mul, one_mul, sub_add_eq_sub_sub]

private theorem flat_cover (π : Family 5) (t l d : Z) :
    ∃ i, Reach (powers π) (t,l,0,d) (flat i) := by
  by_cases e : d = 0
  · subst d
    exact ⟨(l,.inl t), (cycle π).refl _⟩
  obtain ⟨u,hu⟩ := (by decide : ∀ x d : Z, d ≠ 0 → ∃ u : Z, u*d = x)
    (π l t - π l 0) d e
  let n := u.val
  refine ⟨(l,.inr ⟨d,e⟩), _, ⟨n,rfl⟩, ?_⟩
  change (turn π)^[n] (t,l,0,d) = (0,l,0,d)
  rw [flat_iterate, show (n : Z) = u from ZMod.natCast_zmod_val _, hu,
    sub_sub_cancel, Equiv.symm_apply_apply]

private theorem flat_apart (π : Family 5) (i j : Flat) (he : Reach (image π) (flat i) (flat j)) :
    i = j := by
  have same (xs) (t l d : Z) : ∃ s, word π xs (t,l,0,d) = (s,l,0,d) ∧ (d = 0 → s = t) := by
    induction xs with
    | nil => exact ⟨t,rfl,fun _ => rfl⟩
    | cons w xs ih =>
      obtain ⟨s,h,k⟩ := ih
      simp only [word, h, flat_step, Prod.mk.injEq, and_true]
      refine ⟨_, rfl, ?_⟩
      intro e
      rw [e, mul_zero, sub_zero, Equiv.symm_apply_apply, k e]
  obtain ⟨_,⟨xs,rfl⟩,eq⟩ := he
  obtain ⟨l,t|d⟩ := i
  · obtain ⟨s,hs,hk⟩ := same xs t l 0
    rw [hk rfl] at hs
    obtain ⟨k,y|e⟩ := j <;> simp only [flat, hs, Prod.mk.injEq, and_true] at eq
    · rw [eq.1,eq.2]
    · exact False.elim (e.property eq.2.2.2.symm)
  · obtain ⟨s,hs,_⟩ := same xs 0 l d.val
    obtain ⟨k,y|e⟩ := j <;> simp only [flat, hs, Prod.mk.injEq, true_and] at eq
    · exact False.elim (d.property eq.2.2)
    · rw [eq.2.1, Subtype.ext eq.2.2]

/-- A rotation advances the block coordinate by minus the fixed height. -/
theorem clock (π : Family 5) (n : ℕ) (x : Address) :
    ((turn π)^[n] x).2.1 = x.2.1 - (n : Z)*x.2.2.1 ∧ ((turn π)^[n] x).2.2.1 = x.2.2.1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,l,h,d⟩ := x
    rw [Function.iterate_succ_apply]
    obtain ⟨a,b⟩ := ih (turn π (t,l,h,d))
    rw [a, turn_rule, Nat.cast_succ]
    refine ⟨?_, by rw [turn_rule] at b; exact b⟩
    change l-h-(n : Z)*h = l-((n : Z)+1)*h
    ring

private theorem height (π : Family 5) (x y : Address) (e : Reach (image π) x y) :
    x.2.2.1 = y.2.2.1 := by
  obtain ⟨_,⟨xs,rfl⟩,rfl⟩ := e
  induction xs with
  | nil => rfl
  | cons w xs ih => exact ih

private theorem cut (π : Family 5) (t l h d : Z) (hh : h ≠ 0) :
    ∃ x, Reach (powers π) (t,l,h,d) (atZero h x) := by
  obtain ⟨u,hu⟩ := (by decide : ∀ x d : Z, d ≠ 0 → ∃ u : Z, u*d = x) l h hh
  let n := u.val
  let y := (turn π)^[n] (t,l,h,d)
  have a : y.2.1 = 0 := by
    unfold y
    rw [(clock _ _ _).1]
    change l - (n : Z) * h = 0
    rw [show (n : Z) = u from ZMod.natCast_zmod_val _, hu, sub_self]
  have b : h = y.2.2.1 := (clock π n (t,l,h,d)).2.symm
  exact ⟨(y.1,y.2.2.2), _, ⟨n,rfl⟩, show y = _ by
    change y = (y.1,0,h,y.2.2.2)
    rw [← a, b]⟩

variable {π : Family 5} {S : Actions} {I : NZ → Type}

private theorem lift {x y : Address} {S T : Actions} (e : S ⊆ T) (h : Reach S x y) :
    Reach T x y := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,e hf,he⟩

private def assemble (π : Family 5) (H : Closed S) (lo : powers π ⊆ S) (hi : S ⊆ image π)
    (r : ∀ h : NZ, Section S h.val (I h)) : Roots S (Flat ⊕ (Σ h, I h)) where
  point := Sum.elim flat fun s => atZero s.1.val ((r s.1).point s.2)
  cover := by
    rintro ⟨t,l,h,d⟩
    by_cases hh : h = 0
    · subst h
      obtain ⟨i,hi⟩ := flat_cover π t l d
      exact ⟨.inl i, lift lo hi⟩
    obtain ⟨x,hx⟩ := cut π t l h d hh
    obtain ⟨i,he⟩ := (r ⟨h,hh⟩).cover x
    exact ⟨.inr ⟨⟨h,hh⟩,i⟩, H.trans (lift lo hx) he⟩
  apart := by
    have z : ∀ i : Flat, (flat i).2.2.1 = 0 := by rintro ⟨i,x|x⟩ <;> rfl
    rintro (i|⟨h,i⟩) (j|⟨k,j⟩) e
    · exact congrArg Sum.inl (flat_apart π i j (lift hi e))
    · have b : (flat i).2.2.1 = k.val := height π _ _ (lift hi e)
      exact False.elim (k.property (b.symm.trans (z i)))
    · have b : h.val = (flat j).2.2.1 := height π _ _ (lift hi e)
      exact False.elim (h.property (b.trans (z j)))
    · have eq : h = k := Subtype.ext (height π _ _ (lift hi e))
      subst k
      rw [(r h).apart i j e]

/-- The total count is 45 plus the contributions from the four nonzero sections. -/
theorem count_sections [∀ i, Fintype (I i)] (π : Family 5) (H : Closed S)
    (lo : powers π ⊆ S) (hi : S ⊆ image π) (r : ∀ h : NZ, Section S h.val (I h)) :
    mass S 1 / (Nat.card ↥S : ℝ) = (45 : ℝ) + ∑ h, (Fintype.card (I h) : ℝ) := by
  have size : Fintype.card Flat = 45 := by decide
  rw [from_roots H (assemble π H lo hi r), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sigma, size, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat]

end

end Butson.Fifth.Orbit
