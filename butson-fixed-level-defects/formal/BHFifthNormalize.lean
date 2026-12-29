module

public import BHFifthStatement
public import BHP12DecoderNormalize

/-! Index the normalized directions by six digits. The order after the identity
is the translation orbit of the normalized transposition. -/

public section

namespace Butson.Fifth.Arrangement

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

/-- The normalized direction indexed by a digit. -/
@[expose] def hue (i : Fin 6) : Hue :=
  if i = 0 then .a else if i = 1 then .b else if i = 2 then .c
  else if i = 3 then .d else if i = 4 then .f else .e

/-- The corresponding permutation of the five input columns. -/
@[expose] def perm (i : Fin 6) := direction (hue i)

/-- These permutations fix the first two labels. -/
theorem head : ∀ i : Fin 6, perm i 0 = 0 ∧ perm i 1 = 1 := by decide

private theorem different : Function.Injective perm := by
  have read : ∀ i j, perm i 2 = perm j 2 → perm i 3 = perm j 3 → i = j := by decide
  exact fun i j e => read i j (by rw [e]) (by rw [e])

/-- Two normalized output permutations in one affine class coincide. -/
theorem unique {f g : Perm Z} (hf : f 0 = 0 ∧ f 1 = 1) (hg : g 0 = 0 ∧ g 1 = 1)
    (h : Quintic.affine f g) : f = g := by
  obtain ⟨a,b,_,e⟩ := h
  have z := e 0
  rw [hf.1,hg.1,mul_zero,zero_add] at z
  subst b
  have u := e 1
  rw [hf.2,hg.2,mul_one,add_zero] at u
  subst a
  exact Equiv.ext fun t => by rw [e t,one_mul,add_zero]

private theorem decode (f : Perm Z) (hf : f 0 = 0 ∧ f 1 = 1) : ∃ i, perm i = f := by
  obtain ⟨col,a,b,e⟩ := normalize f (Equiv.refl Z)
  have list (col : Hue) : ∃ i, hue i = col := by
    cases col
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨4,rfl⟩
  obtain ⟨i,rfl⟩ := list col
  have nz : a.val ≠ 0 := by
    intro h
    have q := a.val_inv
    rw [h,zero_mul] at q
    exact (by decide : (0 : Z) ≠ 1) q
  exact ⟨i,(unique hf (head i) ⟨a.val,b,nz,e⟩).symm⟩

/-- Independent digit choices at blocks one through four. -/
abbrev Code := Fin 6 × Fin 6 × Fin 6 × Fin 6

/-- Read the four digits in their labelled positions. -/
@[expose] def code (x : Code) : Normalized :=
  ⟨fun i => perm (list5 0 x.1 x.2.1 x.2.2.1 x.2.2.2 i), Equiv.ext neutral,fun _ => head _⟩

/-- Each normalized family has one four-digit code. -/
theorem complete : Function.Bijective code := by
  constructor
  · rintro ⟨a,b,c,d⟩ ⟨u,v,w,z⟩ e
    have eq := congrArg Subtype.val e
    have a1 : a = u := different (congrFun eq 1)
    have b1 : b = v := different (congrFun eq 2)
    have c1 : c = w := different (congrFun eq 3)
    have d1 : d = z := different (congrFun eq 4)
    rw [a1,b1,c1,d1]
  · rintro ⟨π,h0,h⟩
    obtain ⟨a,ha⟩ := decode _ (h 1)
    obtain ⟨b,hb⟩ := decode _ (h 2)
    obtain ⟨c,hc⟩ := decode _ (h 3)
    obtain ⟨d,hd⟩ := decode _ (h 4)
    refine ⟨(a,b,c,d),Subtype.ext (funext fun i => ?_)⟩
    rcases five i with rfl | rfl | rfl | rfl | rfl
    · exact (show perm 0 = Equiv.refl Z from Equiv.ext neutral).trans h0.symm
    · exact ha
    · exact hb
    · exact hc
    · exact hd

/-- Labelled arrangements, with no quotient by matrix equivalence. -/
@[expose] def codes : Code ≃ Normalized := Equiv.ofBijective code complete

/-- Number of normalized arrangements. -/
theorem cardinal : Nat.card Normalized = 1296 := by
  rw [← Nat.card_congr codes, Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_prod, Fintype.card_fin]

/-- Test affine output equivalence by cross multiplying the normalized values. -/
theorem fit (f g : Perm Z) (e : ∀ s, f s * (g 1 - g 0) = g s - g 0) :
    ∃ a : Zˣ, ∃ b : Z, ∀ s, f s = a.val * g s + b := by
  have nz : g 1 - g 0 ≠ 0 := sub_ne_zero.mpr (g.injective.ne (by decide))
  let c := unitAt (g 1 - g 0) nz
  refine ⟨c⁻¹,-(c.inv * g 0),?_⟩
  intro s
  have v : f s = c.inv*(f s * c.val) := by
    rw [mul_comm (f s), ← mul_assoc, c.inv_val, one_mul]
  rw [v, show f s * c.val = _ from e s, mul_sub, sub_eq_add_neg]
  rfl

end

end Butson.Fifth.Arrangement
