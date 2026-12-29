module

public import Cyc22SquareFullSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Representative pairs satisfying the band selection rule. -/
@[expose] def visits (s : ℕ) : Finset Masks := (bandReps s).filter BandVisit

/-- Number of mask pairs in the product of the two full cells. -/
@[expose] def bandWeight (T : Masks) : ℕ :=
  (fullCell T.1).card * (fullCell T.2).card

/-- This is the already specified finite-field maximum on the original
labelled masks, not a scalar assigned to a list of survivors. -/
@[expose] def bandEntry (T : Masks) : ℤ :=
  (T.1.card : ℤ) - (c22OrbitRank T.1 T.2 : ℤ)

/-- Sum of band entries weighted by twice the cell sizes. -/
@[expose] def bandTotal (s : ℕ) : ℤ :=
  ∑ T ∈ visits s, (2 * (bandWeight T : ℤ)) * bandEntry T

theorem band_entry (q : C22ProjectiveRoot) (p : Masks) :
    bandEntry p = loss q (sites p) := by
  rw [bandEntry,loss_sites,c22OrderedFourierMinor_rank_eq_orbitRank]

theorem band_weighted (q : C22ProjectiveRoot) (s : ℕ) :
    2 * (∑ p ∈ shape s s, bandLoss q p) = bandTotal s := by
  rw [← band_cover,Finset.sum_biUnion (band_disjoint s),Finset.mul_sum,bandTotal,
    visits,Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hz : (∑ p ∈ bandBlock T, bandLoss q p) = (bandWeight T : ℤ) * bandLoss q T := by
    calc
      _ = ∑ _p ∈ bandBlock T, bandLoss q T :=
        Finset.sum_congr rfl fun _ hp => band_loss_cell q hp
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,bandBlock,Finset.card_product,bandWeight]
  rw [hz,bandLoss,band_entry q]
  by_cases hv : BandVisit T
  · rw [ite_eq_left hv,ite_eq_left hv,mul_assoc]
  · rw [ite_eq_right hv,ite_eq_right hv,mul_zero,mul_zero]

/-- This holds with no table, equality-case or numeric premise. -/
theorem diagonal_read (q : C22ProjectiveRoot) (s : ℕ) :
    (∑ p ∈ shape s s, trimmed q p) =
      (∑ p ∈ shape s s, tiedLoss q p) + bandTotal s := by
  rw [band_double,band_weighted]

/-- The analytic equal-count test is isolated from all five computations. -/
@[expose] def BandTieFull (q : C22ProjectiveRoot) : Prop :=
  ∀ U V : Shore, U.card = V.card → 6 ≤ U.card → U.card ≤ 10 →
    bandMinority U = bandMinority V → (c22OrderedFourierMinor q U V).rank = U.card

theorem diagonal_total {q : C22ProjectiveRoot} (h : BandTieFull q)
    {s : ℕ} (h₀ : 6 ≤ s) (h₁ : s ≤ 10) :
    (∑ p ∈ shape s s, trimmed q p) = bandTotal s := by
  rw [diagonal_read]
  suffices hz : (∑ p ∈ shape s s, tiedLoss q p) = 0 by rw [hz,zero_add]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_shape.mp hp
  unfold tiedLoss
  split
  · rename_i he
    have hr := h p.1 p.2 (hu.trans hv.symm) (hu.symm ▸ h₀) (hu.symm ▸ h₁) he
    unfold trimmed
    split
    · rw [loss_sites,hr,sub_self]
    · rfl
  · rfl

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
