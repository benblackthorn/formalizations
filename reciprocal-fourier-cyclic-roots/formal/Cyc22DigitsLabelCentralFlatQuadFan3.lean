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

theorem origin3 : (origin (cloud 3)).card < 4 := by decide +kernel

theorem beams3 (u : F) : beamTest 3 u := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_0 (v : F) : spanTest 3 0 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_1 (v : F) : spanTest 3 1 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_2 (v : F) : spanTest 3 2 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_3 (v : F) : spanTest 3 3 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_4 (v : F) : spanTest 3 4 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_5 (v : F) : spanTest 3 5 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_6 (v : F) : spanTest 3 6 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_7 (v : F) : spanTest 3 7 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_8 (v : F) : spanTest 3 8 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_9 (v : F) : spanTest 3 9 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan3_10 (v : F) : spanTest 3 10 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

theorem fans3 (u v : F) : spanTest 3 u v := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n
  · exact fan3_0 v
  · exact fan3_1 v
  · exact fan3_2 v
  · exact fan3_3 v
  · exact fan3_4 v
  · exact fan3_5 v
  · exact fan3_6 v
  · exact fan3_7 v
  · exact fan3_8 v
  · exact fan3_9 v
  · exact fan3_10 v

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
