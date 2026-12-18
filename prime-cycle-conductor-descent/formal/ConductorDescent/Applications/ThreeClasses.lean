module

public import ConductorDescent.Applications.LabelBound
public import ConductorDescent.Applications.DilationSupport
public import ConductorDescent.Applications.DilationSums
import ConductorDescent.Applications.DilationAngles
import ConductorDescent.Applications.DilationSets
import ConductorDescent.Applications.LowPrimitive
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.HighPowers

/-!
# Three nonidentity classes at order 125

On a support of size at most three up to inversion, order-25
labels admit an integer lift. If all order-25 pairs are already
over the fifth roots, the same holds for any such order-125 pair.
-/

public section

namespace ConductorDescent

theorem no_lift_at_twenty_five {N r : ℕ} [NeZero N]
    (hs : normalizedPairs 25 (CyclicTime N) ⊆ normalizedPairs 5 (CyclicTime N))
    {A B : CyclicTime N → ℂ} (hp : SplitPair r A B)
    (hw : (A, B) ∈ normalizedPairs 125 (CyclicTime N))
    (hn : (A, B) ∉ normalizedPairs 5 (CyclicTime N)) :
    ∃ ζ ∈ labels A ∪ labels B, IsPrimitiveRoot ζ 25 ∧
      ¬ Dilation.Lifts 25 (Dilation.classes 25 ζ (labels A ∪ labels B)) := by
  have hh := powers_of_labels (m := 25) hw.1.1 hw.1.2.1
  have neg (ht : IsRow 25 (jointRow A B)) : False := by
    obtain ⟨hx, hy⟩ := joint_alphabet.mp ht
    exact hn (hs (hp.normalized hx hy))
  by_cases h : ∀ z ∈ labels A ∪ labels B, z ^ 5 = 1
  · exact (neg fun x => (pow_mul _ 5 5).trans (h _ (joint_label A B x))).elim
  push Not at h
  obtain ⟨ζ, hζ, hn⟩ := h
  have he : IsPrimitiveRoot ζ 25 := AngleTests.primitive (a := 1) (hh _ hζ) hn
  refine ⟨ζ, hζ, he, fun hf => ?_⟩
  obtain ⟨d, hd, hl, f, hu⟩ := Dilation.compatible he hh hf
  exact neg (lower_by_tilt (n := 1) (by decide : 1 + 1 ≤ 2) hs hp
    (joint_alphabet.mpr ⟨hw.1.1, hw.1.2.1⟩) hu.rows hd hl)

theorem three_classes_suffice {N r : ℕ} [NeZero N]
    (hs : normalizedPairs 25 (CyclicTime N) ⊆ normalizedPairs 5 (CyclicTime N))
    {A B : CyclicTime N → ℂ} (hp : SplitPair r A B)
    (hw : (A, B) ∈ normalizedPairs 125 (CyclicTime N))
    (hc : (((labels A ∪ labels B).image orientedLabel).erase 1).card ≤ 3) :
    (A, B) ∈ normalizedPairs 5 (CyclicTime N) := by
  by_contra hn
  obtain ⟨ζ, hζ, he, hf⟩ := no_lift_at_twenty_five hs hp hw hn
  have hd := Dilation.classes_le (by decide) he (labels A ∪ labels B)
  exact hf (Dilation.three_classes (Dilation.class_one (by decide) hζ)
    (fun _ => Dilation.class_bounds) (hd.trans hc))

end ConductorDescent
