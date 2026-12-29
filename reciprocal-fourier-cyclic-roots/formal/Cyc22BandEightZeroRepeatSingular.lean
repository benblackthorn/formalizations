module

public import Cyc22BandEightZeroRepeatMatrix
public import Cyc22BandEightZeroRepeatCRT

import Cyc22BandEightConstantRowsShore

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)

noncomputable section

namespace BandEight.ZeroRepeat

private theorem major_choice (U : Shore) (m : ℕ)
    (hu : U.card = 8) (hm : majority U = m) :
    ∃ e : Fin 2, (keys U e).card = m ∧ (keys U (opp e)).card = 8 - m := by
  obtain ⟨total, big, _⟩ := ConstantRows.oriented_sizes U 0
  rw [hu] at total
  rw [hm] at big
  rcases le_total (keys U (opp 0)).card (keys U 0).card with h | h
  · rw [max_eq_left h] at big
    exact ⟨0, big, by omega⟩
  · rw [max_eq_right h] at big
    have back : opp (opp (0 : Fin 2)) = 0 := by decide
    exact ⟨opp 0, big, by rw [back]; omega⟩

/-- No repeats means the two actual CRT key sets are disjoint. -/
theorem no_repeat_separates (V : Shore) (beta : Fin 2) (hz : doubles V = 0) :
    Disjoint (keys V beta) (keys V (opp beta)) := by
  have hc := (ConstantRows.oriented_sizes V beta).2.2.trans hz
  have empty := Finset.card_eq_zero.mp hc
  exact Finset.disjoint_left.mpr fun x h1 h2 => by
    have hx := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [empty] at hx
    exact Finset.notMem_empty x hx

/-- Singular as a map between the two original five-dimensional coordinate
spaces. No choice of an ordering or bijection between the shores is needed. -/
theorem positive_zero_repeat_singular
    (q : C22ProjectiveRoot) {U V : Shore} (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (hz : doubles V = 0) :
    ∃ a beta : Fin 2,
      let X := keys U a
      let Y := keys U (opp a)
      let C := keys V beta
      let N := keys V (opp beta)
      let H := omittedCols C N
      let M : Matrix ↥(Xᶜ) (↥H ⊕ ↥Y) ℂ := inverseEntry q Xᶜ H Y N
      X.card = 6 ∧ Y.card = 2 ∧ C.card = 5 ∧ N.card = 3 ∧
        Disjoint C N ∧ H.card = 3 ∧
        Fintype.card ↥(Xᶜ) = 5 ∧ Fintype.card (↥H ⊕ ↥Y) = 5 ∧
        ¬ Function.Injective (Matrix.mulVec M) := by
  have cards := pos
  rw [positiveSites, Finset.mem_filter, mem_shape] at cards
  obtain ⟨⟨hu, hv⟩, _, _⟩ := cards
  change U.card = 8 at hu
  change V.card = 8 at hv
  obtain ⟨a, hX, hY⟩ := major_choice U 6 hu u6
  obtain ⟨beta, hC, hN⟩ := major_choice V 5 hv v5
  have sep := no_repeat_separates V beta hz
  have hH : (omittedCols (keys V beta) (keys V (opp beta))).card = 3 := by
    rw [omittedCols, Finset.card_compl, Finset.card_union_of_disjoint sep, hC, hN, ZMod.card]
  have hZ : Fintype.card ↥((keys U a)ᶜ) = 5 := by
    rw [Fintype.card_coe, Finset.card_compl, hX, ZMod.card]
  have hcols : Fintype.card
      (↥(omittedCols (keys V beta) (keys V (opp beta))) ⊕ ↥(keys U (opp a))) = 5 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hH, hY]
  obtain ⟨R, S, hsR, hsS, sc, sn, nz⟩ := positive_signed_wave q pos a beta
  obtain ⟨g, ⟨j, nonzero⟩, rows⟩ :=
    kernel_of_signed_line q (keys U a) (keys U (opp a)) (keys V beta)
      (keys V (opp beta)) sep R S hsR hsS sc sn nz
  refine ⟨a, beta, hX, hY, hC, hN, sep, hH, hZ, hcols, ?_⟩
  intro injective
  apply nonzero
  have zero := injective (show Matrix.mulVec _ g = Matrix.mulVec _ 0 from by
    funext z
    simpa [Matrix.mulVec, dotProduct] using rows z)
  exact congrFun zero j

end BandEight.ZeroRepeat

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
