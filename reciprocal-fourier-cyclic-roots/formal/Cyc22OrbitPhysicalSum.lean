module

public import Cyc22OrbitPhysicalTerminal
import Mathlib.Data.Fintype.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Only used at total width ≤ 22. At a tie keep the given ordering. -/
noncomputable def c22OrbitSmallRank (U V : Finset (Fin 22)) : ℕ :=
  if U.card ≤ V.card then
    Finset.univ.sup (fun j : Fin 10 => (c22OrbitFieldTable j U V).rank)
  else
    Finset.univ.sup (fun j : Fin 10 => (c22OrbitFieldTable j V U).rank)

private theorem c22Orbit_rank_small (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) (h : U.card + V.card ≤ 22) :
    (c22OrderedFourierMinor q U V).rank = c22OrbitSmallRank U V := by
  unfold c22OrbitSmallRank
  by_cases hs : U.card ≤ V.card
  · rw [ite_eq_left hs]
    exact c22OrderedFourierMinor_rank_eq_maxTen q U V (by omega)
  · rw [ite_eq_right hs, (c22OrderedFourierMinor_rank_swap q U V).symm]
    exact c22OrderedFourierMinor_rank_eq_maxTen q V U (by omega)

/-- The correction is signed for every size, before choosing a branch.
In particular subtraction does not truncate on small masks. -/
theorem c22OrderedFourierMinor_rank_eq_signed_complement (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    ((c22OrderedFourierMinor q U V).rank : ℤ) =
      (U.card : ℤ) + (V.card : ℤ) - 22 +
        ((c22OrderedFourierMinor q Vᶜ Uᶜ).rank : ℤ) := by
  have hv := Finset.card_compl_add_card V
  rw [Fintype.card_fin] at hv
  have hc := c22OrderedFourierMinor_complementary_corank q U V
  omega

/-- Restore rank, not just the minimum-width deficit. The crossed
complement branch needs the dimension correction even on square masks. -/
noncomputable def c22OrbitRank (U V : Finset (Fin 22)) : ℕ :=
  if U.card + V.card ≤ 22 then c22OrbitSmallRank U V
  else U.card + V.card - 22 + c22OrbitSmallRank Vᶜ Uᶜ

/-- Unrestricted positive-exponent Fourier rank: arbitrary mask sizes
and any primitive 22nd root, with no input table or choice of pivots. -/
theorem c22OrderedFourierMinor_rank_eq_orbitRank (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q U V).rank = c22OrbitRank U V := by
  unfold c22OrbitRank
  by_cases h : U.card + V.card ≤ 22
  · rw [ite_eq_left h]
    exact c22Orbit_rank_small q U V h
  rw [ite_eq_right h]
  have hu := Finset.card_compl_add_card U
  have hv := Finset.card_compl_add_card V
  rw [Fintype.card_fin] at hu hv
  have hc := c22OrderedFourierMinor_rank_eq_signed_complement q U V
  rw [c22Orbit_rank_small q Vᶜ Uᶜ (by omega)] at hc
  omega

theorem c22OrderedFourierMinor_rank_root_independent (q q' : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    (c22OrderedFourierMinor q U V).rank = (c22OrderedFourierMinor q' U V).rank :=
  (c22OrderedFourierMinor_rank_eq_orbitRank q U V).trans
    (c22OrderedFourierMinor_rank_eq_orbitRank q' U V).symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
