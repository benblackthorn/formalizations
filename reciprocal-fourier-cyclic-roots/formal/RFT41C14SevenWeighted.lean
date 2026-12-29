module

public import RFT41C14SevenMark

public section

/- Necessary coefficient conditions only. The three powers are applied to exponents in the zero
integer word; no root is reduced as a primitive seventh root modulo seven. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton

attribute [local instance] RF.T41.Fourteen.primeSeven

variable {ψ : ℂ} {C D A B u v : I}

/-- Product of a residue and that residue minus one. -/
@[expose] def bend (u : I) := u*(u-1)
/-- Sum of squared offsets scaled by the two squared affine coordinates. -/
def metric (A B u : I) := A^2*u^2+B^2*(u-1)^2

theorem moment_two (C A B u : I) :
    mark (fun x : I => x^2) C A B u=8*A*B*bend u := by
  unfold mark quad bend
  ring

theorem moment_three (C A B u : I) :
    mark (fun x : I => x^3) C A B u=24*A*B*(bend u*C) := by
  unfold mark quad bend
  ring

theorem moment_four (C A B u : I) :
    mark (fun x : I => (x-C)^4) C A B u=16*A*B*(bend u*metric A B u) := by
  unfold mark quad bend metric
  ring

theorem weighted (hp : IsPrimitiveRoot ψ 7) (na : A≠0) (nb : B≠0)
    (u0 : u≠0) (u1 : u≠1) (uv : u≠v)
    (eq : MarkSum (wave ψ) C D A B u v=0) :
    bend u+bend v=0 ∧ C=D ∧ A^2*(u+v)+B^2*(u+v-2)=0 := by
  have unit := mul_ne_zero u0 (sub_ne_zero.mpr u1)
  have nz {t : I} (n : t≠0) : t*A*B≠0 := mul_ne_zero (mul_ne_zero n na) nb
  have x := transfer_mark hp eq (fun t : I => t^2)
  rw [MarkSum,moment_two,moment_two,← mul_add] at x
  have bal := (mul_eq_zero.mp x).resolve_left (nz (by decide : (8:I)≠0))
  have y := transfer_mark hp eq (fun t : I => t^3)
  rw [MarkSum,moment_three,moment_three,← mul_add] at y
  have sum := (mul_eq_zero.mp y).resolve_left (nz (by decide : (24:I)≠0))
  have same : C=D := by
    apply mul_left_cancel₀ (show bend u≠0 from unit)
    linear_combination sum-D*bal
  rw [← same] at eq
  have z := transfer_mark hp eq (fun t : I => (t-C)^4)
  rw [MarkSum,moment_four,moment_four,← mul_add] at z
  have top := (mul_eq_zero.mp z).resolve_left (nz (by decide : (16:I)≠0))
  have metric_eq : metric A B u=metric A B v := by
    apply mul_left_cancel₀ (show bend u≠0 from unit)
    linear_combination top-(metric A B v)*bal
  refine ⟨bal,same,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr uv)
  unfold metric at metric_eq
  linear_combination metric_eq

/-- The two normalized offsets are the specified value and four in either order. -/
@[expose] def AtPair (u v t : I) : Prop := (u=t ∧ v=4) ∨ (v=t ∧ u=4)
/-- The first spacing equals twice the second up to sign. -/
@[expose] def Twice (A B : I) : Prop := A=2*B ∨ A= -(2*B)
/-- Allowed pair of offsets and the corresponding orientation of the doubled spacing. -/
@[expose] def Rule (u v A B : I) : Prop :=
  (AtPair u v 2 ∧ Twice A B) ∨ (AtPair u v (-1) ∧ Twice B A)

/-- These are scalar statements about one invariant modulo seven,
not a search over normalized masks. -/
theorem bend_pair (u0 : u≠0) (u1 : u≠1) (bal : bend u+bend v=0) :
    AtPair u v 2 ∨ AtPair u v (-1) := by
  have one : ∀ x : I, x≠0 → x≠1 → bend x=2 ∨ bend x=5 ∨ bend x=6 := by decide
  have two : ∀ x : I, bend x=2 → x=2 ∨ x= -1 := by decide
  have five : ∀ x : I, bend x=5 → x=4 := by decide
  have no : ∀ x : I, bend x≠1 := by decide
  have neg : bend v= -bend u := by linear_combination bal
  rcases one u u0 u1 with a|a|a
  · rw [a,show (-2:I)=5 by decide] at neg
    rcases two u a with c|c
    · exact Or.inl (.inl ⟨c,five v neg⟩)
    · exact Or.inr (.inl ⟨c,five v neg⟩)
  · rw [a,show (-5:I)=2 by decide] at neg
    rcases two v neg with c|c
    · exact Or.inl (.inr ⟨c,five u a⟩)
    · exact Or.inr (.inr ⟨c,five u a⟩)
  · rw [a,show (-6:I)=1 by decide] at neg
    exact (no v neg).elim

private theorem two_signs (e : A^2=4*B^2) : Twice A B := by
  have p : (A-2*B)*(A+2*B)=0 := by linear_combination e
  rcases mul_eq_zero.mp p with x|x
  · exact Or.inl (sub_eq_zero.mp x)
  · exact Or.inr (by linear_combination x)

theorem ratio_rule (u0 : u≠0) (u1 : u≠1) (bal : bend u+bend v=0)
    (eq : A^2*(u+v)+B^2*(u+v-2)=0) : Rule u v A B := by
  rcases bend_pair u0 u1 bal with p|p
  · have s : u+v=6 := by rcases p with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> decide
    rw [s,show (6:I)-2=4 by decide,show (6:I)= -1 by decide] at eq
    exact Or.inl ⟨p,two_signs (by linear_combination -eq)⟩
  · have s : u+v=3 := by rcases p with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> decide
    rw [s,show (3:I)-2=1 by decide,show (3:I)= -4 by decide] at eq
    exact Or.inr ⟨p,two_signs (by linear_combination eq)⟩

end RF.T41.Fourteen.Rows.Seven
