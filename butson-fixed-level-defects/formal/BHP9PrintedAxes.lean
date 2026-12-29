module

public import BHP9PrintedPull
public import BHP3OrderedDefects

import BHT11PrimeMarkDimension

public section

namespace BHP9.Printed.Link
open BHP3Rect.Numbered (rows defects)
open Butson.LinearDephase (anchored)
open BHT11Prime.MarkCut (marked OffGram cut)

variable {I K : Type} [Fintype I] [Field K]
variable {A B : Matrix I I ℂ} (e : Link A B)

include e in
theorem cuts (σ : K →+* ℂ) (gramB : OffGram B) (a b u v : I) :
    Module.finrank K ↥(marked (rows σ A) a b) =
      Module.finrank K ↥(marked (rows σ B) u v) := by
  have ca := cut (rows σ A) σ A (fun _ => Iff.rfl) (e.gram gramB) a b
  have cb := cut (rows σ B) σ B (fun _ => Iff.rfl) gramB u v
  exact Nat.add_left_cancel ((ca.symm.trans (e.whole σ)).trans cb)

omit [Fintype I] in
theorem at_mark (L : Submodule K (Matrix I I K)) (a : I) :
    marked L a a = L ⊓ anchored K a := by
  apply Submodule.ext
  intro X
  change (X ∈ L ∧ (∀ j, X a j = 0) ∧ ∀ i, X i a = 0) ↔
    (X ∈ L ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0)
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩, fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

include e in
theorem same_defects (gramB : OffGram B) (a d : I) :
    defects A a = defects B d := by
  have re := e.cuts Complex.ofRealHom gramB a a d d
  have rat := e.cuts (Rat.castHom ℂ) gramB a a d d
  rw [at_mark, at_mark] at re rat
  exact Prod.ext re rat

end BHP9.Printed.Link
