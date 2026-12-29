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

theorem origin1 : (origin (cloud 1)).card < 4 := by decide +kernel

theorem beams1 (u : F) : beamTest 1 u := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_0 (v : F) : spanTest 1 0 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_1 (v : F) : spanTest 1 1 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_2 (v : F) : spanTest 1 2 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_3 (v : F) : spanTest 1 3 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_4 (v : F) : spanTest 1 4 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_5 (v : F) : spanTest 1 5 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_6 (v : F) : spanTest 1 6 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_7 (v : F) : spanTest 1 7 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_8 (v : F) : spanTest 1 8 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_9 (v : F) : spanTest 1 9 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

private theorem fan1_10 (v : F) : spanTest 1 10 v := by
  have hl := ZMod.val_lt v
  rw [← ZMod.natCast_zmod_val v]
  generalize v.val = n at hl ⊢
  interval_cases n <;> decide +kernel

theorem fans1 (u v : F) : spanTest 1 u v := by
  have hl := ZMod.val_lt u
  rw [← ZMod.natCast_zmod_val u]
  generalize u.val = n at hl ⊢
  interval_cases n
  · exact fan1_0 v
  · exact fan1_1 v
  · exact fan1_2 v
  · exact fan1_3 v
  · exact fan1_4 v
  · exact fan1_5 v
  · exact fan1_6 v
  · exact fan1_7 v
  · exact fan1_8 v
  · exact fan1_9 v
  · exact fan1_10 v

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
