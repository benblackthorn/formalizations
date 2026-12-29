module

public import Cyc22DigitsLabelCentralFlatQuadSevenVerdicts
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

variable {g : Sheet} {G : Finset Sheet} {L M : Triple} {δ : F}

variable {e : Entry} {i : Fin 15}

/-- Set of nonzero residues modulo eleven. -/
abbrev units11 : Keys := Finset.univ.erase 0

/-- Moment triple with constant term fixed by its first two coordinates. -/
abbrev coordinate (a u : F) : Triple := ⟨a,u,constantAt a u⟩

/-- Decidable equality of moment triples by component comparison. -/
local instance tripleDecidableEq : DecidableEq Triple := fun A B =>
  decidable_of_iff (A.q = B.q ∧ A.u = B.u ∧ A.e = B.e) (by
    constructor
    · rintro ⟨hq,hu,he⟩
      exact Triple.agree hq hu he
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩)

/-- Candidate moment triples for one quadratic parameter. -/
abbrev options (a : F) : Finset Triple :=
  {coordinate a 0,coordinate a ((cubeLimit a)^3),coordinate a (-((cubeLimit a)^3))}

theorem units_read (a : F) : a ∈ units11 ↔ a ≠ 0 := by simp [units11]

/-- On a nonzero cubic, the equation gives u² = b(q);
taking the third power supplies one of the two square roots. -/
theorem cube_root (h : Legal L) :
    L.u = 0 ∨ L.u = (cubeLimit L.q)^3 ∨ L.u = -((cubeLimit L.q)^3) := by
  by_cases hu : L.u = 0
  · exact .inl hu
  have he : L.u^2 = cubeLimit L.q := by
    apply mul_right_cancel₀ hu
    rw [← h.2.1]
    ring
  have hf : L.u^10 = 1 := ZMod.pow_card_sub_one_eq_one (p := 11) hu
  have hz : (L.u - (cubeLimit L.q)^3)*(L.u + (cubeLimit L.q)^3) = 0 := by
    rw [← he]
    calc
      _ = L.u^2*(1-L.u^10) := by ring
      _ = 0 := by rw [hf,sub_self,mul_zero]
  rcases mul_eq_zero.mp hz with hh|hh
  · exact .inr (.inl (sub_eq_zero.mp hh))
  right
  right
  calc
    _ = L.u + (cubeLimit L.q)^3 - (cubeLimit L.q)^3 := by ring
    _ = _ := by rw [hh,zero_sub]

theorem listed (h : Legal L) : L ∈ options L.q := by
  have ht : L = coordinate L.q L.u := Triple.agree rfl rfl h.2.2
  simp only [options,Finset.mem_insert,Finset.mem_singleton]
  rcases cube_root h with hu | hu | hu
  · exact .inl (ht.trans (congrArg (coordinate L.q) hu))
  · exact .inr (.inl (ht.trans (congrArg (coordinate L.q) hu)))
  exact .inr (.inr (ht.trans (congrArg (coordinate L.q) hu)))

/-- Pairs of candidate triples for two prescribed quadratic parameters. -/
abbrev pairOptions (a d : F) := options a ×ˢ options d

/-- Pairs passing the stationary coefficient tests. -/
abbrev stillPoints (u : Block) (a d : F) :=
  (pairOptions a d).filter fun r => Stays u r.1 r.2

/-- Pairs passing the moving coefficient tests. -/
abbrev movePoints (u : Tapes) (a d : F) :=
  (pairOptions a d).filter fun r => Moves u r.1 r.2

/-- Stationary pair count summed over all nonzero second parameters. -/
abbrev stillCost (u : Block) (a : F) :=
  ∑ d ∈ units11, (stillPoints u a d).card

/-- Moving pair count summed over both nonzero parameters. -/
abbrev moveCost (u : Tapes) :=
  ∑ a ∈ units11, ∑ d ∈ units11, (movePoints u a d).card

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
