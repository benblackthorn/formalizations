module

public import Cyc22DigitsLabelCentralFlatQuadNullArray

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

variable {X Y : Array11} {u v : F} {E : Keys}

/-- The extra negative zero set E is given on the normalized
physical labels, not just by its size. -/
structure Witness (X Y : Array11) (y t : Quartet) (u v : F) (N E : Keys) : Prop where
  ax : zeroMass X
  ay : zeroMass Y
  sx : ∀ s, X s = 0 ↔ s ∈ positions t
  sy : ∀ s, Y s = 0 ↔ s ∉ positions y
  px : ∀ s, frequency X s + frequency Y s = 0 ↔ s ∈ bright v N
  py : ∀ s, frequency X s - frequency Y s = 0 ↔ s ∈ dark u N ∪ E

theorem transported_live {A : Signal} {r a : F} {L : Keys} (ha : a ≠ 0)
    (h : ∀ z, A (changeKey r a z) = 0 ↔ z ∈ L) :
    live A = (changeKeys r a L)ᶜ := by
  ext z
  obtain ⟨s,rfl⟩ := (changeEquiv r ha).surjective z
  change changeKey r a s ∈ live A ↔ changeKey r a s ∈ (changeKeys r a L)ᶜ
  rw [live_mem,Finset.mem_compl,change_mem r ha]
  exact not_congr (h s)

theorem changed_compl (x : F) {e : F} (ha : e ≠ 0) (S : Keys) :
    changeKeys x e (Sᶜ) = (changeKeys x e S)ᶜ := by
  ext z
  obtain ⟨s,rfl⟩ := (changeEquiv x ha).surjective z
  change changeKey x e s ∈ changeKeys x e Sᶜ ↔ changeKey x e s ∈ (changeKeys x e S)ᶜ
  rw [Finset.mem_compl,change_mem x ha,change_mem x ha,Finset.mem_compl]

theorem changed_dark (w d u : F) (N : Keys) :
    changeKeys w d (dark u N) = dark (changeKey w d u) (changeKeys w d N) := by
  simp only [changeKeys,dark,Finset.image_insert]

theorem changed_bright (w v : F) (hd : d ≠ 0) (N : Keys) :
    changeKeys w d (bright v N) = bright (changeKey w d v) (changeKeys w d N) := by
  rw [bright,changed_compl w hd]
  simp only [changeKeys,bright,Finset.image_insert]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
