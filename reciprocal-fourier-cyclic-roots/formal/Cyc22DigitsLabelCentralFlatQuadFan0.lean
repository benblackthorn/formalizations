module

public import Cyc22DigitsLabelCentralFlatQuadBeams
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem origin0 : (origin (cloud 0)).card < 4 := by decide +kernel

theorem beams0 (u : F) : beamTest 0 u := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_0 (v : F) : spanTest 0 0 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_1 (v : F) : spanTest 0 1 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_2 (v : F) : spanTest 0 2 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_3 (v : F) : spanTest 0 3 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_4 (v : F) : spanTest 0 4 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_5 (v : F) : spanTest 0 5 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_6 (v : F) : spanTest 0 6 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_7 (v : F) : spanTest 0 7 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_8 (v : F) : spanTest 0 8 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_9 (v : F) : spanTest 0 9 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan0_10 (v : F) : spanTest 0 10 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

theorem fans0 (u v : F) : spanTest 0 u v := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n
  · exact fan0_0 v
  · exact fan0_1 v
  · exact fan0_2 v
  · exact fan0_3 v
  · exact fan0_4 v
  · exact fan0_5 v
  · exact fan0_6 v
  · exact fan0_7 v
  · exact fan0_8 v
  · exact fan0_9 v
  · exact fan0_10 v

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
