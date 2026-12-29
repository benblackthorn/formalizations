module

public import Cyc22PaleyBandSevenSingleBoardSpots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

variable {R : Type} [DecidableEq R]

/-- Distinctness of the seven board positions. -/
abbrev Clean (p : Cells R) :=
  p.a ∉ ({p.b,p.c,p.d,p.e,p.f,p.g} : Finset R) ∧
  p.b ∉ ({p.c,p.d,p.e,p.f,p.g} : Finset R) ∧ p.c ∉ ({p.d,p.e,p.f,p.g} : Finset R) ∧
  p.d ∉ ({p.e,p.f,p.g} : Finset R) ∧ p.e ∉ ({p.f,p.g} : Finset R) ∧
  p.f ∉ ({p.g} : Finset R)

theorem cleave {x : R} {S : Finset R} {n : ℕ}
    (h : (insert x S).card = n+1) (hs : S.card ≤ n) : x ∉ S ∧ S.card = n := by
  have hn : x ∉ S := by
    intro hx
    rw [Finset.card_insert_of_mem hx] at h
    omega
  rw [Finset.card_insert_of_notMem hn] at h
  exact ⟨hn,Nat.add_right_cancel h⟩

theorem clean_of_seven {p : Cells R} (h : (points p).card = 7) : Clean p := by
  unfold points at h
  obtain ⟨ha,h⟩ := cleave (n := 6) h Finset.card_le_six
  obtain ⟨hb,h⟩ := cleave (n := 5) h Finset.card_le_five
  obtain ⟨hc,h⟩ := cleave (n := 4) h Finset.card_le_four
  obtain ⟨hd,h⟩ := cleave (n := 3) h Finset.card_le_three
  obtain ⟨he,h⟩ := cleave (n := 2) h Finset.card_le_two
  obtain ⟨hf,_⟩ := cleave (n := 1) h (by rw [Finset.card_singleton])
  exact ⟨ha,hb,hc,hd,he,hf⟩

theorem expand {p : Cells R} (h : Clean p) (f : R → ℤ) :
    (∑ x ∈ points p, f x) = addUp (slide p f) := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  rw [points,Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_insert hc,
    Finset.sum_insert hd,Finset.sum_insert he,Finset.sum_insert hf,Finset.sum_singleton]
  rfl

theorem slide_congr {p : Cells R} {S : Type} {f g : R → S}
    (h : ∀ x ∈ points p, f x = g x) : slide p f = slide p g := by
  rw [coordinates]
  dsimp only [slide]
  refine ⟨h _ ?_,h _ ?_,h _ ?_,h _ ?_,h _ ?_,h _ ?_,h _ ?_⟩ <;> simp [points]

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
