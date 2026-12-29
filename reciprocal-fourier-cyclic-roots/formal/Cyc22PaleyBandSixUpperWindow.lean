module

public import Cyc22PaleyBandSixUpperTables
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

/-- Exactly three plus and two minus coordinates. No test here
requires the two prime-key sets to be disjoint. -/
structure Window (P N : Keys) where
  /-- Selected subset of the positive sites in the five-place window. -/
  Z : Keys
  /-- Selected subset of the negative sites in the five-place window. -/
  W : Keys
  z : Z ⊆ P
  w : W ⊆ N
  nz : Z.card = 3
  nw : W.card = 2

variable {P N : Keys}

theorem choose_window (hp : 3 ≤ P.card) (hn : 2 ≤ N.card) : Nonempty (Window P N) := by
  obtain ⟨Z,hz,nz⟩ := Finset.exists_subset_card_eq hp
  obtain ⟨W,hw,nw⟩ := Finset.exists_subset_card_eq hn
  exact ⟨⟨Z,W,hz,hw,nz,nw⟩⟩

namespace Window

variable (p : Window P N)

theorem number : Fintype.card (Spots p.Z p.W) = 5 := by
  change Fintype.card (↥p.Z ⊕ ↥p.W) = 5
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,p.nz,p.nw]

/-- Enumeration of the five chosen sites retaining their parity tags. -/
@[expose] def select (i : Fin 5) : Spots P N :=
  match (Fintype.equivFinOfCardEq p.number).symm i with
  | .inl x => .inl ⟨x.val,p.z x.property⟩
  | .inr x => .inr ⟨x.val,p.w x.property⟩

theorem plus {x : F} (hx : x ∈ p.Z) :
    ∃ i, p.select i = .inl ⟨x,p.z hx⟩ := by
  refine ⟨Fintype.equivFinOfCardEq p.number (.inl ⟨x,hx⟩),?_⟩
  rw [select,Equiv.symm_apply_apply]

theorem minus {x : F} (hx : x ∈ p.W) :
    ∃ i, p.select i = .inr ⟨x,p.w hx⟩ := by
  refine ⟨Fintype.equivFinOfCardEq p.number (.inr ⟨x,hx⟩),?_⟩
  rw [select,Equiv.symm_apply_apply]

end Window

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
