module

public import ConductorDescent.Support.Nineteen.OverlapCancellation
import ConductorDescent.Support.Nineteen.PrimeLengths
import ConductorDescent.Interval.SpectrumCharacter

/-!
# Examples for the prime partitions and overlap tests
-/

public section

namespace ConductorDescent.Examples.AtNineteen

open Statements Statements.Order19 Finset

open Interval.Spectrum

/-- The mixed length list in reverse order, with its unique representative. -/
theorem lag_parts :
    ∃! M, M ∈ fortyParts ∧ [7,7,7,7,7,5].Perm M := by
  obtain ⟨M,hM,e⟩ := (prime_parts_of_forty.2.2.2 [7,7,7,7,7,5]).mp (by decide +kernel)
  exact ⟨M,⟨hM,e⟩,fun N hN => prime_parts_of_forty.2.1 N hN.1 M hM (hN.2.symm.trans e)⟩

/-- Test a primitive character on the first four sites and compare
the two lag orientations on adjacent blocks of five sites each. -/
theorem consecutive_sites :
    ∃ (U V W : Finset Time) (f : Time →* ℂ), U.card = 4 ∧ V.card = 5 ∧ W.card = 5 ∧
      Disjoint V W ∧ Function.Injective f ∧ ∑ x ∈ U, f x ≠ 0 ∧
      ∃ t, overlap V W t⁻¹ % 5 ≠ overlap V W t % 5 := by
  let f : Time →* ℂ := {
    toFun x := χ x.toAdd
    map_one' := character_zero
    map_mul' x y := character_add _ _ }
  let a := Multiplicative.ofAdd (1 : ZMod 19)
  let U := ({1,a,a^2,a^3} : Finset Time)
  let V := insert (a^4) U
  let W := ({a^5,a^6,a^7,a^8,a^9} : Finset Time)
  have hu : U.card = 4 := by decide +kernel
  have hv : V.card = 5 := by decide +kernel
  have hw : W.card = 5 := by decide +kernel
  have d : Disjoint V W := by decide +kernel
  exact ⟨U,V,W,f,hu,hv,hw,d,fun _ _ h => congrArg Multiplicative.ofAdd
    (character_injective h),(block_overlaps_at_nineteen.1 U hu).1 f,
    not_forall.mp (block_overlaps_at_nineteen.2 V W hv hw d)⟩

end ConductorDescent.Examples.AtNineteen
