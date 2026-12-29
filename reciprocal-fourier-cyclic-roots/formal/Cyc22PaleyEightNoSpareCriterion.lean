module

public import Cyc22PaleyEightNoSpareSigns
public import Cyc22SquareNullity

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

variable {U V : Shore} {q : C22ProjectiveRoot}

theorem positive_solution {m n : ℕ} (p : (U,V) ∈ positiveSites q m n) :
    ∃ A B, On q U V A B := by
  apply physical_channels (q := q) (U := U) (V := V)
  have h := (Finset.mem_filter.mp p).2.2
  simp only [loss_sites] at h
  change (0:ℤ) < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
  omega

theorem exact_signs (p : (U,V) ∈ positiveSites q 8 9) :
    ((U,V) ∉ deleted) ↔ ∀ A B, On q U V A B → Sharp q V A B := by
  constructor
  · intro hd A B e
    constructor
    · intro t
      exact ⟨fun hs => Classical.byContradiction fun ht => hd (add_even p e ht hs),e.plus t⟩
    intro t
    exact ⟨fun hs => Classical.byContradiction fun ht => hd (add_odd p e ht hs),e.minus t⟩
  intro sharp hd
  obtain ⟨hv,W,hs,hw⟩ := (deleted_iff q).mp hd
  obtain ⟨A,B,e⟩ := positive_solution hw
  have v := sharp A B (restrict hs e)
  have rev : W ⊆ V :=
    recover (by intro t ht; exact (v.1 t).mp (e.plus t ht))
      (by intro t ht; exact (v.2 t).mp (e.minus t ht))
  have hs₁ : W.card = 10 := (mem_shape.mp (Finset.mem_filter.mp hw).1).2
  have := Finset.card_le_card rev
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
