module

public import Cyc22Shared93Claim
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Field.ZMod

public section

namespace Cyc22.Rect.Grading.Regular.Singleton.Panel

open Cyc22.Shared93 (Key)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Image of the selected layer under dilation followed by translation. -/
@[expose] def spread (y a : Key) (X : Finset Key) : Finset Key :=
  X.image (fun x => y+a*x)

theorem point_inj (y : Key) {a : Key} (nz : a≠0) :
    Function.Injective (fun x : Key => y+a*x) := by
  intro i j e
  exact mul_left_cancel₀ nz (add_left_cancel e)

theorem spread_card (X : Finset Key) (y : Key) {a : Key} (nz : a≠0) :
    (spread y a X).card=X.card := Finset.card_image_of_injective _ (point_inj y nz)

theorem spread_inj (y : Key) {a : Key} (nz : a≠0) :
    Function.Injective (spread y a) := by
  intro X T eq
  apply Finset.ext
  intro x
  have e (S : Finset Key) :
      y+a*x ∈ spread y a S ↔ x∈S := by
    rw [spread,Finset.mem_image]
    exact ⟨fun ⟨z,h,w⟩ => (point_inj y nz w) ▸ h,fun h => ⟨x,h,rfl⟩⟩
  rw [← e X,eq,e T]

end Cyc22.Rect.Grading.Regular.Singleton.Panel
