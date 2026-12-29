module

public import Cyc22EraseFourSort

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Avoid even one reciprocal in the finite partition. The orientation
uses the ratio of H to I and writes the cubic with I first. -/
abbrev Pattern (p : Ticket) (r u v : F) : Prop :=
  p.H₂ ≠ 0 ∧ p.I₂ = -(r*p.H₂) ∧ p.I₃ ≠ 0 ∧ u*p.H₃ = v*p.I₃

/-- Quadratic vanishing alternative or one of four explicit ticket patterns. -/
abbrev Specific (p : Ticket) : Prop :=
  (p.H₂ ≠ 0 ∧ p.I₂ = 0) ∨
  Pattern p 6 7 9 ∨ Pattern p 5 4 6 ∨ Pattern p 2 2 4 ∨ Pattern p 1 7 4

/-- Exchange of left and right moments with the corresponding shift reflection. -/
@[expose] def mirror (p : Ticket) : Ticket :=
  ⟨p.mass,6*p.mass-p.shift,p.I₂,p.H₂,p.I₃,p.H₃⟩

/-- Prescribed ratio of quadratic invariants and linear relation on cubic invariants. -/
abbrev Collision (h i : Points F) (r u v : F) : Prop :=
  h.second = r*i.second ∧ u*i.third + v*h.third = 0

/-- Vanishing first quadratic invariant or one of four collision patterns. -/
abbrev Bad (h i : Points F) : Prop := h.second = 0 ∨
  Collision h i 6 7 9 ∨ Collision h i 5 4 6 ∨ Collision h i 2 2 4 ∨ Collision h i 1 7 4

variable {p : Ticket} {h i : Points F}

theorem collide {r u v : F} (t : Pattern p r u v)
    (e : quad p h i = 0) (f : cube p h i = 0) : Collision h i r u v := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨nh,eq,ni,cr⟩ := t
  constructor
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ nh
    calc
      _ = quad p h i := by rw [quad,eq]; ring
      _ = _ := by rw [e,mul_zero]
  · apply mul_left_cancel₀ ni
    calc
      _ = u*(p.I₃*i.third) + v*p.I₃*h.third := by ring
      _ = u*cube p h i := by rw [← cr,cube]; ring
      _ = _ := by rw [f,mul_zero,mul_zero]

theorem from_specific (t : Specific p) (e : quad p h i = 0) (f : cube p h i = 0) :
    Bad h i := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases t with ⟨nh,n⟩ | t | t | t | t
  · rw [quad,n,zero_mul,add_zero] at e
    exact Or.inl ((mul_eq_zero.mp e).resolve_left nh)
  · exact Or.inr (Or.inl (collide t e f))
  · exact Or.inr (Or.inr (Or.inl (collide t e f)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (collide t e f))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (collide t e f))))

theorem oriented (t : Specific p ∨ Specific (mirror p))
    (e : quad p h i = 0) (f : cube p h i = 0) : Bad h i ∨ Bad i h := by
  rcases t with t | t
  · exact Or.inl (from_specific t e f)
  · right
    apply from_specific t
    · exact (add_comm _ _).trans e
    · exact (add_comm _ _).trans f

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
