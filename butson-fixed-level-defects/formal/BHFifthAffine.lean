module

public import BHFifthStatement
public import BHP12ModelChange

import BHP12DecoderNormalize
import BHFifthSections
import Mathlib.Data.Fintype.Perm

/-! The double affine orbit of the transposition and the inversion example. -/

public section

namespace Butson.Fifth

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

private abbrev Linear := {σ : Perm Z // Quintic.affine σ (Equiv.refl Z)}

private def line (p : Orbit.NZ × Z) : Linear :=
  ⟨fibre (unitAt p.1.val p.1.property) p.2, p.1.val,p.2,p.1.property,fun _ => rfl⟩

private theorem coordinates : Function.Bijective line := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    have eq : ∀ x : Z, a.val*x + b = c.val*x + d := fun x =>
      Equiv.congr_fun (congrArg Subtype.val he) x
    have z := eq 0
    simp only [mul_zero, zero_add] at z
    subst d
    have u := eq 1
    rw [mul_one,mul_one,add_left_inj] at u
    rw [Subtype.ext u]
  · rintro ⟨σ,a,b,ha,k⟩
    exact ⟨(⟨a,ha⟩,b),Subtype.ext (Equiv.ext fun x => (k x).symm)⟩

private theorem hundred : Nat.card {σ : Perm Z // ¬Quintic.affine σ (Equiv.refl Z)} = 100 := by
  classical
  have size : Fintype.card Linear = 20 := by
    rw [← Fintype.card_congr (Equiv.ofBijective line coordinates),
      Fintype.card_prod, ZMod.card, show Fintype.card Orbit.NZ = 4 by decide]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_perm, ZMod.card, size]
  decide

private theorem translate (label : Hue) : label = .a ∨
    ∃ a b d : Z, a ≠ 0 ∧ ∀ x, direction label x = a * swap 0 1 (x+d) + b := by
  cases label with
  | a => exact Or.inl rfl
  | b => exact Or.inr ⟨1,3,2,by decide,by decide⟩
  | c => exact Or.inr ⟨1,2,3,by decide,by decide⟩
  | d => exact Or.inr ⟨3,3,4,by decide,by decide⟩
  | e => exact Or.inr ⟨3,0,1,by decide,by decide⟩
  | f => exact Or.inr ⟨4,1,0,by decide,by decide⟩

private theorem nonaffine (σ : Perm Z) (h : ¬Quintic.affine σ (Equiv.refl Z)) :
    ∃ a b c d : Z, a ≠ 0 ∧ c ≠ 0 ∧ ∀ x, σ x = a * swap 0 1 (c*x+d) + b := by
  obtain ⟨label,u,v,e⟩ := normalize σ (Equiv.refl Z)
  have live : u.val ≠ 0 := by
    intro hu
    have k := u.val_inv
    rw [hu,zero_mul] at k
    exact (by decide : (0 : Z) ≠ 1) k
  rcases translate label with rfl | ⟨a,b,d,ha,hσ⟩
  · exact False.elim (h ⟨u.val,v,live,fun x => by rw [e,neutral]⟩)
  · have nz : ∀ p q : Z, p ≠ 0 → q ≠ 0 → p*q ≠ 0 := by decide
    refine ⟨u.val*a,u.val*b+v,1,d,nz _ _ live ha,by decide,fun x => ?_⟩
    rw [e,hσ,Equiv.refl_apply,one_mul]
    ring

private theorem outside (a c d : Z) (ha : a ≠ 0) (hc : c ≠ 0) :
    ¬∀ x : Z, a * swap 0 1 (c*x+d) =
      (a * swap 0 1 (c+d) - a * swap 0 1 d)*x + a * swap 0 1 d := by
  revert a c d
  decide

/-- All hundred nonaffine permutations occur, and none of the twenty affine ones do. -/
theorem double_orbit : DoubleOrbit := by
  refine ⟨hundred, fun σ => ⟨nonaffine σ, ?_⟩⟩
  rintro ⟨a,b,c,d,ha,hc,h⟩ ⟨u,v,_,e⟩
  have k (x : Z) : a * swap 0 1 (c*x+d) = u*x + v - b :=
    eq_sub_of_add_eq ((h x).symm.trans (e x))
  have k0 := k 0
  have k1 := k 1
  rw [mul_zero,zero_add,mul_zero,zero_add] at k0
  rw [mul_one,mul_one] at k1
  apply outside a c d ha hc
  intro x
  rw [k,k0,k1]
  ring

private theorem translate_two : ∀ k x : Z, inversion k x = Quintic.J k (x-2) + 2 := by decide

/-- An affine choice in the common input, plus a common output translation. -/
theorem inversion_related : Related Quintic.J inversion := by
  refine ⟨fibre 1 (-2),1,0,fun _ => 1,fun _ => 2,?_⟩
  intro k x
  change inversion k x = (1 : Z) * Quintic.J (1*k+0) (1*x + -2) + 2
  rw [one_mul, one_mul, one_mul, add_zero, ← sub_eq_add_neg, translate_two]

/-- The exact phase correction in the original printed row and column coordinates. -/
theorem inversion_change : InversionChange := by
  constructor
  · intro x
    by_cases h : x = 0
    · subst x
      rw [ZMod.inv_zero]
      decide
    exact (ZMod.inv_eq_of_mul_eq_one 5 x _ ((by decide :
      ∀ u : Z, u ≠ 0 → u * inversion 1 u = 1) x h)).symm
  · intro s a t y
    change ZMod.stdAddChar (s*t+a*inversion s y) =
      ZMod.stdAddChar (a*2) * ZMod.stdAddChar (s*t+a*Quintic.J s (y-2))
    rw [translate_two, ← AddChar.map_add_eq_mul]
    congr 1
    ring

end

end Butson.Fifth
