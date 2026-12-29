module

public import Cyc22ReverseOverlapFour

/-! Use a single ordered zero-row set and frequency set for every pair of short equations. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {R S C D : Keys} {P a : Signal} {b : ℂ}

/-- The raw equations at q and total zero at augmentation, before any reduction modulo eleven. -/
abbrev Vanishes (q : C22ProjectiveRoot) (H : Fin 3 → F) (E : Fin 4 → F)
    (Y D : Keys) : Prop :=
  ∀ t ∈ D, ∀ u ∈ D, (block (phase q) H E Y t u).det = 0 ∧
    (block (fun _ => (1 : ℤ)) H E Y t u).det = 0

theorem Chart.supply (c : Chart R S C D) (z : Border q R S C D P a b) :
    ∃ (h : Order (R ∪ S)ᶜ 3) (e : Order Cᶜ 4),
      Function.Injective (key h) ∧ Function.Injective (key e) ∧
        (∑ j, key e j) = 0 ∧ Vanishes q (key h) (key e) (S.erase 0) D := by
  let h := (Finset.equivFinOfCardEq c.holes).symm
  let e := (Finset.equivFinOfCardEq c.free).symm
  refine ⟨h, e, key_injective h, key_injective e, ?_, ?_⟩
  · exact (key_sum e (fun z => z)).trans c.centered
  · intro t ht u hu
    exact ⟨z.singular ht hu h e, mass_zero _ _ _ _ _⟩

theorem raw_supply {U V : Shore}
    (hp : (U, V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1)) (hu : doubles U = 1) :
    ∃ (R S C D : Keys) (h : Order (R ∪ S)ᶜ 3) (e : Order Cᶜ 4), Chart R S C D ∧
      Function.Injective (key h) ∧ Function.Injective (key e) ∧
        (∑ j, key e j) = 0 ∧ Vanishes q (key h) (key e) (S.erase 0) D := by
  obtain ⟨R, S, C, D, c, A, B, _, z⟩ := physical_border hp hu
  obtain ⟨h, e, rest⟩ := c.supply z
  exact ⟨R, S, C, D, h, e, c, rest⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
