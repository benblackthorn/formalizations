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

theorem origin2 : (origin (cloud 2)).card < 4 := by decide +kernel

theorem beams2 (u : F) : beamTest 2 u := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_0 (v : F) : spanTest 2 0 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_1 (v : F) : spanTest 2 1 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_2 (v : F) : spanTest 2 2 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_3 (v : F) : spanTest 2 3 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_4 (v : F) : spanTest 2 4 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_5 (v : F) : spanTest 2 5 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_6 (v : F) : spanTest 2 6 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_7 (v : F) : spanTest 2 7 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_8 (v : F) : spanTest 2 8 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_9 (v : F) : spanTest 2 9 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan2_10 (v : F) : spanTest 2 10 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

theorem fans2 (u v : F) : spanTest 2 u v := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n
  · exact fan2_0 v
  · exact fan2_1 v
  · exact fan2_2 v
  · exact fan2_3 v
  · exact fan2_4 v
  · exact fan2_5 v
  · exact fan2_6 v
  · exact fan2_7 v
  · exact fan2_8 v
  · exact fan2_9 v
  · exact fan2_10 v

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
