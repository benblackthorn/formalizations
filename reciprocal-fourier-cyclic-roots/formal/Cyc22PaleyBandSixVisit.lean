module

public import Cyc22PaleySixFieldCount
public import Cyc22SquareLossBudget
public import Cyc22SquareFullWeight
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- A directed six-square, before the factor two for transposition. -/
@[expose] def live (q : C22ProjectiveRoot) : Finset Masks :=
  (shape 6 6).filter fun p => BandVisit p ∧ 0 < loss q (sites p)

/-- No fitting hypothesis has been added to the original visit predicate. -/
theorem visit_shape {U V : Shore} (hu : U.card = 6) (hv : V.card = 6)
    (h : BandVisit (U,V)) :
    Fits (U,V) ∧
    ((majority U = 5 ∧ majority V = 4 ∧ doubles V = 0) ∨
     (majority U = 5 ∧ majority V = 3 ∧ doubles V = 0) ∨
     (majority U = 4 ∧ majority V = 3 ∧ doubles V ≤ 1)) := by
  obtain ⟨a,b,c⟩ := split_numbers U
  obtain ⟨d,e,f⟩ := split_numbers V
  change doubles V < bandMinority U ∧ bandMinority U < bandMinority V at h
  constructor
  · change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
    omega
  · omega

theorem live_iff {q : C22ProjectiveRoot} {U V : Shore} :
    (U,V) ∈ live q ↔
      U.card = 6 ∧ V.card = 6 ∧ BandVisit (U,V) ∧
        (c22OrderedFourierMinor q U V).rank = 5 := by
  rw [live,Finset.mem_filter,mem_shape]
  constructor
  · rintro ⟨⟨hu,hv⟩,h,hl⟩
    change U.card = 6 at hu
    change V.card = 6 at hv
    have hb := loss_budget (by omega : U.card ≤ V.card) (visit_shape hu hv h).1 hl
    simp only [loss_sites] at hb hl
    exact ⟨hu,hv,h,by omega⟩
  · rintro ⟨hu,hv,h,hr⟩
    refine ⟨⟨hu,hv⟩,h,?_⟩
    simp only [loss_sites]
    omega

/-- The affine-weighted sum is exactly twice a physical cardinality.
Every live label contributes one, never a higher multiplicity. -/
theorem band (q : C22ProjectiveRoot) :
    bandTotal 6 = 2 * ((live q).card : ℤ) := by
  rw [← band_weighted q,live,← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨U,V⟩ := p
  obtain ⟨hu,hv⟩ := mem_shape.mp hp
  change U.card = 6 at hu
  change V.card = 6 at hv
  by_cases h : BandVisit (U,V)
  · rw [bandLoss,ite_eq_left h]
    by_cases hl : 0 < loss q (sites (U,V))
    · rw [ite_eq_left (show BandVisit (U,V) ∧ 0 < loss q (sites (U,V)) from ⟨h,hl⟩)]
      have hb := loss_budget (by omega : U.card ≤ V.card) (visit_shape hu hv h).1 hl
      omega
    · have hn : ¬ (BandVisit (U,V) ∧ 0 < loss q (sites (U,V))) := fun he => hl he.2
      rw [ite_eq_right hn]
      have hz := loss_nonneg q (sites (U,V))
      omega
  · have hn : ¬ (BandVisit (U,V) ∧ 0 < loss q (sites (U,V))) := fun he => h he.1
    rw [bandLoss,ite_eq_right h,ite_eq_right hn]

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
