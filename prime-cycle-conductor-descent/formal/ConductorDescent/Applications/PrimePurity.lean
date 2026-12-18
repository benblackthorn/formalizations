module

public import ConductorDescent.Applications.PureAt
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Applications.DilationAngles
import ConductorDescent.Applications.DilationSets
import ConductorDescent.Applications.DyadicPowers
import ConductorDescent.Applications.SignRestriction
import ConductorDescent.Applications.LabelBound
import ConductorDescent.Applications.PowerLabels

/-!
# Prime multipliers above 53

The diagonal argument treats all primes larger than 128. On the
remaining interval the lift test on four signed classes supplies a
compatible multiplier strictly smaller than the prime.
-/

public section

namespace ConductorDescent

/-- Purity at order ten suffices for every alphabet of order five times
a prime above 53. -/
theorem prime_purity (h₂ : PureAt 2) {q : ℕ} (hq : q.Prime) (hl : 53 < q) : PureAt q := by
  by_cases hu : 128 < q
  · exact large_prime_purity h₂ hq hu
  intro A B hp ha hb
  have hw := powers_of_labels ha hb
  by_cases hc : ∀ z ∈ labels A ∪ labels B, z = 1
  · exact ⟨fun i => hc _ (Finset.mem_union_left _ (label_mem A i)),
      fun i => hc _ (Finset.mem_union_right _ (label_mem B i))⟩
  push Not at hc
  obtain ⟨ζ, hz, hn⟩ := hc
  have : NeZero q := ⟨hq.ne_zero⟩
  have hζ : IsPrimitiveRoot ζ q := isPrimitiveRoot_of_mem_nthRootsFinset hq
    ((Polynomial.mem_nthRootsFinset hq.pos _).mpr (hw _ hz)) hn
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  have hd := Dilation.classes_le (q := q) (by omega) hζ (labels A ∪ labels B)
  have hf := Dilation.four_classes hq hl (by omega)
    (Dilation.class_one hq.two_le hz) (fun _ => Dilation.class_bounds)
    (hd.trans (hp.label_bound (by decide)))
  obtain ⟨d, hd, hl', f, hg⟩ := Dilation.compatible hζ hw hf
  have h₅ : q.Coprime 5 := hq.coprime_iff_not_dvd.mpr fun h =>
    hl.not_ge ((Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide))
  exact pure_of_compatible h₂ hq h₅ hp (joint_alphabet.mpr ⟨ha, hb⟩) hg.rows hd hl'

end ConductorDescent
