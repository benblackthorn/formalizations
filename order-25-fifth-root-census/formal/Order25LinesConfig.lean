module

public import Order25LinesStatement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Define the configuration of a chart and identify when two charts give the same
configuration. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] primeFiveFact

/-- A row permutation in each fibre before normalization by affine output changes. -/
abbrev Profile := F → Equiv.Perm F
/-- Offset functions in fibre-first order before taking the phase quotient. -/
abbrev Raw := F → F → F

/-- Equality of all five labelled projective directions. -/
@[expose]
def Align (π σ : Profile) : Prop :=
  ∃ a c : F → F, (∀ k, a k ≠ 0) ∧ ∀ k s, σ k s = a k * π k s + c k

/-- Equality of offsets modulo common affine rows, the corresponding
    line directions, and the constants removed by projectivization. -/
@[expose]
def Residual (π : Profile) (X Y : Raw) : Prop :=
  ∃ f g b d : F → F, ∀ k s,
    Y k s = X k s + f s + k*g s + b k * π k s + d k

/-- The fibre labels align and the offset difference belongs to the phase gauge. -/
@[expose]
def Same (B C : Chart) : Prop := Align B.π C.π ∧ Residual B.π B.D C.D

variable {B C D : Chart} {π σ τ : Profile} {X Y Z : Raw}

theorem Align.refl (π : Profile) : Align π π :=
  ⟨fun _ => 1,fun _ => 0,fun _ => one_ne_zero,fun k s => by simp⟩

theorem Align.symm (h : Align π σ) : Align σ π := by
  obtain ⟨a,c,ha,he⟩ := h
  refine ⟨(fun k => (a k)⁻¹),(fun k => -((a k)⁻¹*c k)),fun k => inv_ne_zero (ha k),?_⟩
  intro k s
  rw [he,mul_add,← mul_assoc,inv_mul_cancel₀ (ha k),one_mul]
  ring

theorem Align.trans (h : Align π σ) (h' : Align σ τ) : Align π τ := by
  obtain ⟨a,c,ha,he⟩ := h
  obtain ⟨u,v,hu,hv⟩ := h'
  refine ⟨(fun k => u k*a k),(fun k => u k*c k+v k),
    (fun k => mul_ne_zero (hu k) (ha k)),?_⟩
  intro k s
  rw [hv,he]
  ring

theorem Residual.refl (π : Profile) (X : Raw) : Residual π X X :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun k s => by simp⟩

theorem Residual.symm (h : Residual π X Y) : Residual π Y X := by
  obtain ⟨f,g,b,d,h⟩ := h
  refine ⟨(fun s => -f s),(fun s => -g s),(fun k => -b k),(fun k => -d k),?_⟩
  intro k s
  rw [h]
  ring

theorem Residual.trans (h : Residual π X Y) (h' : Residual π Y Z) :
    Residual π X Z := by
  obtain ⟨f,g,b,d,h⟩ := h
  obtain ⟨f',g',b',d',h'⟩ := h'
  refine ⟨(fun s => f s+f' s),(fun s => g s+g' s),
    (fun k => b k+b' k),(fun k => d k+d' k),?_⟩
  intro k s
  rw [h',h]
  ring

theorem Residual.rebase (h : Residual σ X Y) (he : Align π σ) :
    Residual π X Y := by
  obtain ⟨a,c,_,hc⟩ := he
  obtain ⟨f,g,b,d,h⟩ := h
  refine ⟨f,g,(fun k => b k*a k),(fun k => d k+b k*c k),?_⟩
  intro k s
  rw [h,hc]
  ring

theorem Same.refl (B : Chart) : Same B B := ⟨Align.refl _,Residual.refl _ _⟩

theorem Same.symm (h : Same B C) : Same C B :=
  ⟨h.1.symm,h.2.symm.rebase h.1.symm⟩

theorem Same.trans (h : Same B C) (h' : Same C D) : Same B D :=
  ⟨h.1.trans h'.1,h.2.trans (h'.2.rebase h.1)⟩

/-- The equivalence relation on charts that preserves the ordered profile labels and phase class. -/
@[expose]
def sameSetoid : Setoid Chart where
  r := Same
  iseqv := ⟨Same.refl,fun h => Same.symm h,fun h k => Same.trans h k⟩

/-- Charts modulo independent output alignment and the four phase changes. -/
abbrev Config := Quotient sameSetoid

/-- The class of a chart before the common row and affine fibre substitutions. -/
@[expose]
def point (B : Chart) : Config := Quotient.mk sameSetoid B

theorem point_eq (B C : Chart) : point B = point C ↔ Same B C :=
  ⟨Quotient.exact,Quotient.sound (s := sameSetoid) (a := B) (b := C)⟩

theorem point_onto : Function.Surjective point := by
  intro x
  refine Quotient.inductionOn x ?_
  exact fun B => ⟨B,rfl⟩

end LegendrePairs.Order25.Lines.Orbit
