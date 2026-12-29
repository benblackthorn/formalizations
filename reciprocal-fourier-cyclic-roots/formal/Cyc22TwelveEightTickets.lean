module

public import Cyc22TwelveEightPositive
public import Cyc22PlaneIncidences
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Choose three omitted addresses inside one class, then keep both parity choices and the hole. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Minority key, omitted class, and the actual three missing row addresses. -/
abbrev Block := Σ _ : F × Bool, Keys

/-- The three additional fields are majority parity, missing column key, and odd class. -/
abbrev Ticket := Block × (Bool × F × Bool)

/-- Actual three-subsets, rather than sequences or orbits. -/
@[expose] noncomputable def blocks : Finset Block :=
  (Finset.univ : Finset (F × Bool)).sigma fun u =>
    (Plane.paint u.1 (Plane.mark u.2)).powersetCard 3

/-- No division by the two sign choices or the two row orientations. -/
@[expose] noncomputable def tickets : Finset Ticket :=
  blocks ×ˢ (Finset.univ : Finset (Bool × F × Bool))

/-- Original masks in original order. -/
@[expose] noncomputable def encode (a : Ticket) : Masks :=
  (Plane.placed a.2.1 (a.1.2)ᶜ {a.1.1.1}, Plane.columns a.2.2.1 a.2.2.2)

theorem legal {t h : F} {δ b ε : Bool} {C : Keys} :
    ((⟨(t, δ), C⟩ : Block), b, h, ε) ∈ tickets ↔
      C ⊆ Plane.paint t (Plane.mark δ) ∧ C.card = 3 := by
  simp only [tickets, Finset.mem_product, blocks, Finset.mem_sigma, Finset.mem_univ,
    Finset.mem_powersetCard, true_and, and_true]

theorem block_size : blocks.card = 220 := by
  have f (u : F × Bool) : ((Plane.paint u.1 (Plane.mark u.2)).powersetCard 3).card = 10 := by
    rw [Finset.card_powersetCard, (Plane.paint_sizes u.1 (Plane.mark_sign u.2)).2]; decide
  rw [blocks, Finset.card_sigma]
  simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    ZMod.card]; decide

theorem ticket_size : tickets.card = 9680 := by
  rw [tickets, Finset.card_product, block_size, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
