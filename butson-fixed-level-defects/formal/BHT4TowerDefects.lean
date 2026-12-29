module

public import BHP3OrderedDefects

public import BHT4TowerLetters
public import BHP3StackReal
public import BHP3BucketRational
public import BHP3DefectGauge
public import BHP3LiteralTangent

public section

/- The rational input uses ℚ-valued arrays. No restriction-of-scalars
   interpretation of a real tangent space enters these dimensions. -/
namespace BHT4Block.Tower

open BHP3Rect.Paired (phase)
open BHP3Rect.Square (action)
open BHP3Rect.Full (still stillAll)
open BHP3Rect.Stack (tangent gauge_in real_dimension rational_dimension)
open BHP3Rect.Numbered (rows defects rows_read)
open Butson.LinearDephase (anchored tangent_finrank)
open BHT4Block.Physical

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (r : ℕ)

theorem real_full :
    Module.finrank ℝ (tangent Complex.ofRealHom (phase ζ hζ) (exponent r)) =
      Module.finrank ℂ (represented (C ζ hζ) r) := by
  have e := transfer r (still (action (phase ζ hζ) (exponent r) 1))
    (represented (C ζ hζ) r) (cyclic_iff ζ hζ r)
  exact (real_dimension (balanced ζ hζ r 1 (by decide))).trans e.finrank_eq

theorem rational_full :
    Module.finrank ℚ (tangent (Rat.castHom ℂ) (phase ζ hζ) (exponent r)) =
      Module.finrank ℂ (represented (G ζ hζ) r) := by
  have e := transfer r (stillAll (action (phase ζ hζ) (exponent r)))
    (represented (G ζ hζ) r) (joint_iff ζ hζ r)
  exact (rational_dimension ζ hζ (exponent r) (balanced ζ hζ r)).trans e.finrank_eq

private theorem remove_gauge {K : Type} [Field K] (σ : K →+* ℂ)
    (a : Word r) (H : Subgroup Full)
    (h : Module.finrank K (tangent σ (phase ζ hζ) (exponent r)) =
      Module.finrank ℂ (represented H r)) :
    (Module.finrank K ↥(rows σ (matrix ζ hζ r) ⊓ anchored K a) : ℝ) =
      dephased H r := by
  have k := (tangent_finrank a _ (gauge_in (balanced ζ hζ r 1 (by decide)) σ)).1
  have card : 1 ≤ 2 * Fintype.card (Word r) := by
    rw [order]
    change 0 < 2 * 10 ^ r
    positivity
  rw [← entries_eq, rows_read]
  change _ = (Module.finrank ℂ (represented H r) : ℝ) -
    (2 * (Fintype.card (Word r) : ℝ) - 1)
  rw [← h,k,Nat.cast_add,Nat.cast_sub card,Nat.cast_mul,Nat.cast_one]
  norm_num

theorem actual_defects (a : Word r) :
    ((defects (matrix ζ hζ r) a).1 : ℝ) = dephased (C ζ hζ) r ∧
    ((defects (matrix ζ hζ r) a).2 : ℝ) = dephased (G ζ hζ) r :=
  ⟨remove_gauge ζ hζ r Complex.ofRealHom a _ (real_full ζ hζ r),
   remove_gauge ζ hζ r (Rat.castHom ℂ) a _ (rational_full ζ hζ r)⟩

end BHT4Block.Tower
