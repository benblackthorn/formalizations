module

public import BHP6DitaQForce

import BHP6DitaQMake
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

noncomputable section

namespace BHP6.Dita.Rational
open Site
open BHMain.Exceptional

/-- Projection to the parameter that survives for every unit phase. -/
def firstOnly (c : ℂ) : ↥(RationalTangent c) →ₗ[ℚ] ℚ where
  toFun Y := select c Y 0
  map_add' X Y := congrFun (map_add (select c) X Y) 0
  map_smul' t X := congrFun (map_smul (select c) t X) 0

variable {c : ℂ}

theorem first_bijective (hc : ‖c‖ = 1) (hn : ¬ Gaussian c) :
    Function.Bijective (firstOnly c) := by
  constructor
  · intro X Y e
    apply faithful hc
    have hx := only_line hc hn X.property
    have hy := only_line hc hn Y.property
    funext j
    fin_cases j
    · exact e
    · exact hx.1.trans hy.1.symm
    · exact hx.2.1.trans hy.2.1.symm
    · exact hx.2.2.trans hy.2.2.symm
  · intro t
    obtain ⟨X,hX⟩ := first_always hc t
    exact ⟨X, congrFun hX 0⟩

/-- Four rational coordinates when both parts of the unit phase are rational. -/
def fourChart (hc : ‖c‖ = 1) (hg : Gaussian c) :
    ↥(RationalTangent c) ≃ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearEquiv.ofBijective (select c) ⟨faithful hc, all_four hc hg⟩

/-- One rational coordinate when the unit phase lies outside the Gaussian rationals. -/
def oneChart (hc : ‖c‖ = 1) (hn : ¬ Gaussian c) : ↥(RationalTangent c) ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective (firstOnly c) (first_bijective hc hn)

theorem four (hc : ‖c‖ = 1) (hg : Gaussian c) :
    held (Rat.castHom ℂ) (board c) o o = 4 := by
  change Module.finrank ℚ ↥(RationalTangent c) = 4
  rw [(fourChart hc hg).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem one (hc : ‖c‖ = 1) (hn : ¬ Gaussian c) :
    held (Rat.castHom ℂ) (board c) o o = 1 := by
  change Module.finrank ℚ ↥(RationalTangent c) = 1
  rw [(oneChart hc hn).finrank_eq]
  simp

end BHP6.Dita.Rational
