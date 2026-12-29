module

public import BHSecantOrbitBase

import BHSecantOrbitLines

/-! Read an invariant function at one representative per class. This gives a
linear equivalence for any family of labels satisfying the local edge test. -/

public section

namespace Butson.Secant.Orbit

open DirectionLaw.Modes

noncomputable section

variable {p : ℕ} [Fact p.Prime] {π : Equiv.Perm (ZMod p)} {U : Set (ZMod p)ˣ}
  {L : ZMod p → Type} (C : ∀ c, Code π U c (L c))

private abbrev Labels (L : ZMod p → Type) :=
  (ZMod p × (ZMod p ⊕ (ZMod p)ˣ)) ⊕ ((ZMod p)ˣ × Sigma L)

private def encode : State p → Labels L
  | (t, l, h, d) =>
    if hh : h = 0 then
      .inl (l, if hd : d = 0 then .inl t else .inr (Units.mk0 d hd))
    else
      let z := l / h
      let c := t - z * d
      let r := if z = 0 then leave π c 1 d else d
      .inr (Units.mk0 h hh, ⟨c, (C c).label r⟩)

private def rep : Labels L → State p
  | .inl (l, .inl t) => (t, l, 0, 0)
  | .inl (l, .inr d) => (0, l, 0, d.val)
  | .inr (h, ⟨c, a⟩) => vertex h c 1 (Function.surjInv (C c).onto a)

private theorem encode_vertex (h : (ZMod p)ˣ) (c z d : ZMod p) :
    encode C (vertex h c z d) =
      .inr (h, ⟨c, (C c).label (if z = 0 then leave π c 1 d else d)⟩) := by
  have e : h.val * z / h.val = z := (div_eq_iff h.ne_zero).mpr (mul_comm _ _)
  rw [vertex, encode, dite_eq_right h.ne_zero]
  dsimp only
  rw [e, add_sub_cancel_right, Units.mk0_val]

private theorem encode_rep (a : Labels L) : encode C (rep C a) = a := by
  rcases a with ⟨l, t | d⟩ | ⟨h, c, a⟩
  · simp [rep, encode]
  · rw [rep, encode, dite_eq_left rfl, dite_eq_right d.ne_zero, Units.mk0_val]
  · rw [rep, encode_vertex, ite_eq_right one_ne_zero, Function.surjInv_eq (C c).onto a]

private theorem split_state (x : State p) :
    (∃ t l d, x = (t, l, 0, d)) ∨
      ∃ h c z d, x = vertex h c z d := by
  obtain ⟨t, l, h, d⟩ := x
  by_cases e : h = 0
  · exact .inl ⟨t, l, d, by rw [e]⟩
  refine .inr ⟨Units.mk0 h e, t - (l / h) * d, l / h, d, ?_⟩
  rw [vertex, Units.val_mk0, sub_add_cancel, mul_div_cancel₀ _ e]

private theorem preserved (u : (ZMod p)ˣ) (hu : u ∈ U) (x : State p) :
    encode C (step (blocks π) u x) = encode C x := by
  rcases split_state x with ⟨t, l, d, rfl⟩ | ⟨h, c, z, d, rfl⟩
  · rw [zero_step]
    by_cases hd : d = 0
    · rw [hd, sendT, mul_zero, sub_zero, Equiv.symm_apply_apply]
    · rw [encode, encode, dite_eq_left rfl, dite_eq_left rfl, dite_eq_right hd,
        dite_eq_right hd]
  have hn : u.inv ≠ 0 := u⁻¹.ne_zero
  by_cases hz : z = 0
  · subst z
    have hi : Function.LeftInverse (leave π c u) (entrance π c (-u)) :=
      leave_entrance π c u
    obtain ⟨b, rfl⟩ := Finite.surjective_of_injective hi.injective d
    rw [leave_step π, leave_entrance, encode_vertex, encode_vertex,
      ite_eq_right (neg_ne_zero.mpr hn), ite_eq_left rfl, ((C c).stable u hu b).2]
  by_cases he : z = u.inv
  · subst z
    rw [enter_step π, encode_vertex, encode_vertex, ite_eq_left rfl, ite_eq_right hn,
      ((C c).stable u hu d).1]
  rw [ordinary_step π h u c d hz he, encode_vertex, encode_vertex, ite_eq_right hz,
    ite_eq_right (sub_ne_zero.mpr he)]

variable (hU : 1 ∈ U)

include hU in
private theorem read_rep (f : State p → ℂ) (hf : f ∈ values (blocks π) U) (x : State p) :
    f (rep C (encode C x)) = f x := by
  rcases split_state x with ⟨t, l, d, rfl⟩ | ⟨h, c, z, d, rfl⟩
  · by_cases hd : d = 0
    · simp [hd, encode, rep]
    rw [encode, dite_eq_left rfl, dite_eq_right hd, rep, Units.val_mk0]
    exact (zero_line hU hf t l hd).symm
  have read (r : ZMod p) :
      f (vertex h c 1 (Function.surjInv (C c).onto ((C c).label r))) =
        f (vertex h c 1 r) :=
    (C c).connect _ (line_stable hU hf h c) _ _ (Function.surjInv_eq (C c).onto _)
  rw [encode_vertex, rep, read]
  by_cases hz : z = 0
  · rw [hz, ite_eq_left rfl, special_line hU hf]
  · rw [ite_eq_right hz, ordinary_line hU hf h c d hz]

private def read : values (blocks π) U ≃ₗ[ℂ] (Labels L → ℂ) where
  toFun f a := f.val (rep C a)
  invFun g := ⟨fun x => g (encode C x), fun u hu x => congrArg g (preserved C u hu x)⟩
  left_inv f := Subtype.ext (funext (read_rep C hU f.val f.property))
  right_inv g := funext fun a => congrArg g (encode_rep C a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The zero first frequency accounts for p² stationary modes and p(p−1)
translation classes. Each remaining first frequency contributes all local labels. -/
theorem rank_of_code : CodeRank := by
  intro q _ σ V hV L _ C
  let := Fintype.ofFinite (Labels L)
  rw [(read C hV).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card]
  unfold Labels
  rw [Nat.card_sum, Nat.card_prod, Nat.card_sum, Nat.card_prod, Nat.card_sigma,
    Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.mul_add q, Nat.mul_sub q, mul_one, sq, two_mul]
  have hq : q ≤ q * q := Nat.le_mul_of_pos_left q (Fact.out : q.Prime).pos
  omega

end

end Butson.Secant.Orbit
