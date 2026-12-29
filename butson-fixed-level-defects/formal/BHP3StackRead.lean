module

public import BHP3StackSystem

public section

/- The scalar extension uses the very same ordered pair of rows.
In particular opposite row equations are not discarded. -/
namespace BHP3Rect.Stack
open Rows

variable {I K L J : Type} [Field K] [Field L] [Fintype I]

theorem embedding (σ : K →+* L) : Function.Injective σ := by
  intro x y h
  by_contra hn
  have e := map_mul σ (x-y) (x-y)⁻¹
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn),map_one,map_sub,h,sub_self,zero_mul] at e
  exact one_ne_zero e

theorem satisfies_map (σ : K →+* L) (w : J → F → K) (A : I → I → F)
    (x : I × I → K) : Satisfies w A x ↔
      Satisfies (fun a t => σ (w a t)) A (fun p => σ (x p)) := by
  have e (a : J) (i k : I) :
      σ (checkRow (w a) A x i k) =
        checkRow (fun t => σ (w a t)) A (fun p => σ (x p)) i k := by
    simp only [checkRow,map_sum,map_mul,map_sub]
  constructor
  · intro h a i k
    rw [← e,h a i k,map_zero]
  · intro h a i k
    apply embedding σ
    rw [e,h a i k,map_zero]

theorem valid_row (χ : Phase ℂ) (A : I → I → F) (u : F) (x : I × I → ℂ) :
    Valid χ A u x ↔ ∀ i k, checkRow (fun t => χ.val (u*t)) A x i k = 0 :=
  ⟨fun h i k => all_rows h i k,fun h i k _ => h i k⟩

theorem valid_one (χ : Phase ℂ) (A : I → I → F) (x : I × I → ℂ) :
    Valid χ A 1 x ↔ ∀ i k, checkRow χ.val A x i k = 0 := by
  simpa only [one_mul] using valid_row χ A 1 x

end BHP3Rect.Stack
