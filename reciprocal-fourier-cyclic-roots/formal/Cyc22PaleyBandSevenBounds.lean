module

public import Cyc22PaleyBandSevenSupport
public import Cyc22PaleySixEightCount
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

variable {q : C22ProjectiveRoot} {T p : Masks} {m n : ℕ}

/-- Every actual square extension at size seven is fitting and positive.
Positivity before the extension supplies the required slack. -/
theorem lift_face (hm : m ≤ 7) (hn : 7 ≤ n)
    (hp : p ∈ positiveSites q m n) (hT : T ∈ faces 7 p) :
    T ∈ positiveSites q 7 7 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  obtain ⟨ht,hb⟩ := mem_faces.mp hT
  obtain ⟨ha,hc⟩ := mem_shape.mp ht
  have hsl : Slack p := by
    by_contra he
    have h := edge_full q p (by omega) hf he
    rw [loss_sites,h] at hl
    omega
  have hb' : Below p T := hb
  have h := loss_mono q (sites_subset.mpr hb')
  exact Finset.mem_filter.mpr ⟨ht,fits_of_slack hb' (by omega) hsl,by omega⟩

/-- The only possible row deletion forces exactly seven unselected
coordinate columns. The obstruction at eight is a physical empty set. -/
theorem possibilities (hT : T ∈ positiveSites q 7 7) :
    ((base q T).1.card = 6 ∧ (base q T).2.card = 7) ∨
    ((base q T).1.card = 7 ∧ 7 ≤ (base q T).2.card ∧ (base q T).2.card ≤ 10) := by
  let B := base q T
  have hs := mem_shape.mp (Finset.mem_filter.mp hT).1
  have hu : B.1.card ≤ T.1.card := Finset.card_le_card (base_below q T).1
  have hv : T.2.card ≤ B.2.card := Finset.card_le_card (base_below q T).2
  obtain ⟨hf,hl⟩ := positive_base hT
  have h : 0 < loss q (sites B) := by rw [show loss q (sites B) = 1 from hl]; decide
  have hb := loss_budget (q := q) (U := B.1) (V := B.2) (by omega) hf h
  change (B.2.card : ℤ) + 4 * loss q (sites B) ≤ 2 * B.1.card at hb
  have he : ¬ (B.1.card = 6 ∧ B.2.card = 8) := by
    intro h68
    have hB : B ∈ positiveSites q 6 8 :=
      Finset.mem_filter.mpr ⟨mem_shape.mpr h68,hf,h⟩
    rw [six_eight_empty q] at hB
    exact Finset.notMem_empty _ hB
  change (B.1.card = 6 ∧ B.2.card = 7) ∨
    (B.1.card = 7 ∧ 7 ≤ B.2.card ∧ B.2.card ≤ 10)
  omega

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
