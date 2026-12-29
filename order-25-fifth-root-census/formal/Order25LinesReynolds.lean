module

public import Order25LinesFixedFibre
import Mathlib.Algebra.Field.ZMod

/-! Lift a fixed vector through an equivariant map by averaging four iterates. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

variable {A X Y : Type} [AddCommGroup A] [Module F A]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- A U-fixed vector in the image of D lifts to a T-fixed vector by averaging the four iterates
of T. -/
theorem average_lift (T : A →ₗ[F] A) (U : X →ₗ[F] X) (D : A →ₗ[F] X)
    (period : ∀ a, T (T (T (T a))) = a)
    (comm : ∀ a, D (T a) = U (D a)) (x : X) (hx : U x = x)
    (h : ∃ a, D a = x) : ∃ a, T a = a ∧ D a = x := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(4 : F)⁻¹ • (a + T a + T (T a) + T (T (T a))),?_,?_⟩
  · rw [map_smul,map_add,map_add,map_add,period]
    apply congrArg (fun z : A => (4 : F)⁻¹ • z)
    ac_rfl
  · have four : (4 : F) • x = x+x+x+x := by
      rw [show (4 : F) = 1+1+1+1 by decide]
      simp only [add_smul,one_smul]
    simp only [map_smul,map_add,comm,ha,hx]
    rw [← four,smul_smul,inv_mul_cancel₀ (by decide : (4 : F) ≠ 0),one_smul]

theorem fixed_exact [Fintype A] [Fintype X] [Fintype Y]
    (T : A →ₗ[F] A) (U : X →ₗ[F] X) (V : Y →ₗ[F] Y)
    (D : A →ₗ[F] X) (P : X →ₗ[F] Y)
    (tp : ∀ a, T (T (T (T a))) = a)
    (up : ∀ x, U (U (U (U x))) = x)
    (commD : ∀ a, D (T a) = U (D a))
    (commP : ∀ x, P (U x) = V (P x))
    (ontoP : Function.Surjective P)
    (kernelP : ∀ x, P x = 0 ↔ ∃ a, D a = x) :
    Nat.card (Held U) * Nat.card (Silent T D) =
      Nat.card (Held V) * Nat.card (Held T) := by
  refine split_fibre T U V D P (fun a => (kernelP _).mpr ⟨a,rfl⟩) ?_ ?_ ?_ ?_
  · intro a ha
    rw [← commD,ha]
  · intro x hx
    rw [← commP,hx]
  · exact fun y hy => average_lift U V P up commP y hy (ontoP y)
  · exact fun x hx he => average_lift T U D tp commD x hx ((kernelP x).mp he)

end LegendrePairs.Order25.Lines.Orbit.Tame
