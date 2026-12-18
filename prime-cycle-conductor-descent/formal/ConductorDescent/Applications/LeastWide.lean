module

public import ConductorDescent.Applications.LeastSample
import ConductorDescent.Applications.FourBinary
public import ConductorDescent.Applications.MotionOrientation
import ConductorDescent.Boundary.Roots

/-!
# Residue widths of the moving heights

At a primitive twenty-fifth root of the parameter, an anchor
contributes only a multiple of five to each exponent. Thus the
residue restrictions already proved at conductor twenty-five
apply to the two integer height vectors.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

/-- At least one support modulo five has size four or more.
A binary support forces a full opposing support. -/
@[expose]
def Wide (U V : Heights) : Prop :=
  (4 ≤ wordWidth (reduction U) ∨ 4 ≤ wordWidth (reduction V)) ∧
    (wordWidth (reduction U) ≤ 2 → wordWidth (reduction V) = 5) ∧
    (wordWidth (reduction V) ≤ 2 → wordWidth (reduction U) = 5)

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {z : ℂ}

theorem sample_word (ha : IsRow 5 A) (hz : IsPrimitiveRoot z 25) (U : Heights) :
    IsResidueWord z (vary A U z) (reduction U) := by
  have hp := powers ha (by decide : 5 ∣ 25) hz U
  choose e he hm using fun i => hz.eq_pow_of_pow_eq_one (show (vary A U z i) ^ 25 = 1 from hp i)
  refine ⟨fun i => ⟨e i, he i⟩, fun i => ⟨(hm i).symm, ?_⟩⟩
  have hs : z ^ ((e i : ℤ) - U i) = A i := by
    rw [zpow_sub₀ (hz.ne_zero (by decide)), zpow_natCast, hm, vary,
      mul_div_cancel_right₀ _ (zpow_ne_zero _ (hz.ne_zero (by decide)))]
  have ht : IsPrimitiveRoot (z ^ 5) 5 := hz.pow (by decide) (by decide)
  have hh : (z ^ 5) ^ ((e i : ℤ) - U i) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hs, zpow_natCast]
    exact ha i
  change (U i : ZMod 5) = (e i : ZMod 5)
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  exact (ht.zpow_eq_one_iff_dvd _).mp hh

theorem Primitive.wide (hp : Primitive U V) (hf : Frame A B U V 5) : Wide U V := by
  have hz := Boundary.root_primitive 25 (by decide)
  obtain ⟨hh, hc, _⟩ := sample hf hp.active (n := 1) (by decide) hz
  have hu := sample_word hf.first hz U
  have hv := sample_word hf.second hz V
  exact ⟨Triples.wide_member hh hc hz hu hv, FourBlocks.binary_requires_five hh hc hz hu hv⟩

end ConductorDescent.MinimalMotion
