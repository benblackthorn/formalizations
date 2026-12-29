module

public import Cyc22SquareTideBoundaries

public import Mathlib.LinearAlgebra.Matrix.Rank

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem left_ten {q : ℂ} {U V : Shore}
    (size : U.card=10) (bad : (block q U V).rank<10) :
    ∃ w : ↥U → ℂ,w≠0 ∧ (block q V U).mulVec w=0 := by
  have rank : (block q V U).rank=(block q U V).rank :=
    at_transpose q U V
  have dim : (block q V U).rank+
      Module.finrank ℂ (LinearMap.ker (block q V U).mulVecLin)=10 := by
    rw [← Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker]
    simp [size]
  by_contra no
  have bot : LinearMap.ker (block q V U).mulVecLin=⊥ := by
    refine le_antisymm ?_ bot_le
    intro w h
    have z : w=0 := by
      by_contra nz
      have hw := LinearMap.mem_ker.mp h
      rw [Matrix.mulVecLin_apply] at hw
      exact no ⟨w,nz,hw⟩
    simp [z]
  rw [bot,rank] at dim
  have eq : (block q U V).rank=10 := by simpa using dim
  exact (Nat.ne_of_lt bad) eq

theorem drop_ten {q : ℂ} {U V : Shore} {y : Site} {w : Site → ℂ}
    (size : U.card=10) (hit : y∈U) (nz : w y≠0)
    (law : ∀ j : ↥V,(∑ i∈U,w i*addr q i j.val)=0) :
    (block q U V).rank<10 := by
  rw [←erased_factor hit nz law]
  have h := (Matrix.rank_mul_le_left (rowPlan U y w) (block q (U.erase y) V)).trans
    (Matrix.rank_le_card_width _)
  have d : Fintype.card ↥(U.erase y)=9 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hit, size]
  rw [d] at h
  exact Nat.lt_succ_of_le h

end Tide
end Regular
end Grading
end Cyc22.Rect
