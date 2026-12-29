module

public import Cyc22SquareLossBudget
public import Cyc22DigitsLabelSigns
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Either physical parity can be the majority. -/
abbrev Sides (U : Shore) (X Y : Keys) : Prop :=
  (keys U 0 = X ∧ keys U 1 = Y) ∨ (keys U 1 = X ∧ keys U 0 = Y)

theorem sides (U : Shore) :
    ∃ X Y, Sides U X Y ∧ X.card = majority U ∧ Y.card = bandMinority U := by
  rw [← key_majority,← Tie.smaller]
  rcases le_total (keys U 0).card (keys U 1).card with h|h
  · exact ⟨keys U 1,keys U 0,.inr ⟨rfl,rfl⟩,(max_eq_right h).symm,(min_eq_left h).symm⟩
  · exact ⟨keys U 0,keys U 1,.inl ⟨rfl,rfl⟩,(max_eq_left h).symm,(min_eq_right h).symm⟩

theorem cover {V : Shore} (hv : V.card = 11) {C D : Keys} (ho : Sides V C D) :
    (C ∩ D).card = doubles V ∧ (C ∪ D).card + doubles V = 11 := by
  suffices (C ∩ D).card = doubles V ∧ C.card + D.card = 11 by
    refine ⟨this.1,?_⟩
    rw [← this.1,Finset.card_union_add_card_inter]
    exact this.2
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨key_inter V,(key_total V).trans hv⟩
  · rw [Finset.inter_comm,Nat.add_comm]
    exact ⟨key_inter V,(key_total V).trans hv⟩

/-- Width and overlap cases with layer sizes nine and two or eight and three. -/
abbrev Classes (a b d e r : ℕ) : Prop :=
  (a = 9 ∧ b = 2 ∧ (e = 4 ∨ e = 5) ∧ r = 0) ∨
  (a = 8 ∧ b = 3 ∧ d = 6 ∧ e = 5 ∧ (r = 0 ∨ r = 1))

/-- Only four occupancy tuples. No restriction on the row overlap
other than the original fitting hypotheses is used here. -/
theorem gate {q : C22ProjectiveRoot} {U V : Shore} (hu : U.card = 11) (hv : V.card = 11)
    (hf : Fits (U,V)) (ho : bandMinority U ≤ bandMinority V)
    (hk : (c22OrderedFourierMinor q U V).rank ≤ 9) :
    Classes (majority U) (bandMinority U) (majority V) (bandMinority V) (doubles V) := by
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  have hl : 0 < loss q (sites (U,V)) := by
    rw [loss_sites]
    dsimp only
    omega
  obtain ⟨hs,hr,_⟩ := positive_bounds (hu.trans hv.symm).le hf hl
  rw [min_eq_right (show majority V ≤ majority U by omega),min_eq_left ho] at hs
  unfold Classes
  omega

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
