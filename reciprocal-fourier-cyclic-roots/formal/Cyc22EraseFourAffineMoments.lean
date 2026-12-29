module

public import Cyc22EraseFourReject

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Linear coordinate centered at the given residue with prescribed slope. -/
@[expose] def line (z r x : F) : F := r*(x-z)

/-- Application of a centered linear coordinate to all selected positions. -/
@[expose] def adjusted (z r : F) (h : Points F) : Points F :=
  ⟨line z r h.o,line z r h.a,line z r h.b,line z r h.c⟩

theorem adjust_sum (z r : F) (h : Points F) :
    (adjusted z r h).sum = r*(h.sum-4*z) := by
  simp only [Points.sum,adjusted,line]
  ring

theorem adjust_two (z r : F) (h : Points F) :
    (adjusted z r h).second = r^2*h.second := by
  simp only [Points.second,Points.e2,adjusted,line,Points.sum]
  ring

theorem adjust_three (z r : F) (h : Points F) :
    (adjusted z r h).third = r^3*h.third := by
  simp only [Points.third,Points.e2,Points.e3,adjusted,line,Points.sum]
  ring

variable {h i : Points F}

theorem adjust_collision {a b c : F} (z r : F) (u : Collision h i a b c) :
    Collision (adjusted z r h) (adjusted z r i) a b c := by
  constructor
  · rw [adjust_two,adjust_two,u.1]
    ring
  · rw [adjust_three,adjust_three]
    calc
      _ = r^3 * (b*i.third+c*h.third) := by ring
      _ = _ := by rw [u.2,mul_zero]

theorem adjust_bad (z r : F) (e : Bad h i) :
    Bad (adjusted z r h) (adjusted z r i) := by
  rcases e with u | u | u | u | u
  · exact Or.inl (by rw [adjust_two,u,mul_zero])
  · exact Or.inr (Or.inl (adjust_collision z r u))
  · exact Or.inr (Or.inr (Or.inl (adjust_collision z r u)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (adjust_collision z r u))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (adjust_collision z r u))))

/-- Scaled displacement from the reference grid coordinate. -/
@[expose] def relative (c : Key) (r : F) (x : Key) := line (c.val:F) r (x.val:F)

theorem normal (c v : Key) (vc : v ≠ c) :
    ∃ r : F, relative c r c = 0 ∧ relative c r v = 1 ∧ Function.Injective (relative c r) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have unit : ∀ x : F, x ≠ 0 → ∃ t : F, t ≠ 0 ∧ t*x = 1 := by decide
  obtain ⟨r,n,e⟩ := unit _ (sub_ne_zero.mpr (key_ne vc))
  refine ⟨r,by simp [relative,line],e,?_⟩
  intro x y g
  have h : (x.val:F) - c.val = (y.val:F) - c.val := mul_left_cancel₀ n g
  have pq : (x.val:F) = (y.val:F) := by
    calc
      _ = (x.val:F) - c.val + c.val := by ring
      _ = _ := by rw [h]; ring
  by_contra ne
  exact key_ne ne pq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
