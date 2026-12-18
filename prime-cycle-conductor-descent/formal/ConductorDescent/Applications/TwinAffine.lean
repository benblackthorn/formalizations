module

public import ConductorDescent.Applications.TwinCanonical
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# The trace obstruction on every ten-set

One common affine change suffices to put the ten-set
in canonical form. Apply the same change to the two
outer masks and both sign words.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples OddCatalog

variable {L S D : Part} {u v : Coeffs} {a : ZMod 29}

private theorem paired (ha : a ≠ 0) (b t : ZMod 29) (L S D : Part) :
    pairing (pull a b L) (pull a b S) (pull a b D) t = pairing L S D (a * t) := by
  have he (X Y Z : Part) (s : ZMod 29) : pairing X Y Z s = edge X Y s + 2 * edge X Z s := by
    simp only [pairing, weight, edge, mul_add, mul_left_comm _ (2 : ZMod 5),
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [he, edge_pull ha, edge_pull ha, he]

private theorem Placed.pullback (h : Placed L S D) (ha : a ≠ 0) (b : ZMod 29) :
    Placed (pull a b L) (pull a b S) (pull a b D) := by
  have he {X Y : Part} (hx : Disjoint X Y) : Disjoint (pull a b X) (pull a b Y) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      Finset.disjoint_left.mp hx (pull_mem.mp h₁) (pull_mem.mp h₂)
  refine ⟨he h.first, he h.second, he h.separate, ?_, fun t => ?_⟩
  · rw [pull_card ha, pull_card ha, h.mass]
  rw [paired ha, paired ha, mul_neg, h.skew]

private theorem law_pull (h : Law L S D u v) (ha : a ≠ 0) (b : ZMod 29) :
    Law (pull a b L) (pull a b S) (pull a b D)
      (fun i => u (a * i + b)) (fun i => v (a * i + b)) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  intro t
  have hx := h (a * t)
  unfold trace norm at hx
  rw [← e.sum_comp, ← e.sum_comp (fun i => (ink L + weight S D) i *
    (ink L + weight S D) (i + a * t)), ← e.sum_comp (fun i => ink L i * ink L (i + a * t)),
    ← e.sum_comp (fun i => v i * v (i + a * t))] at hx
  have he (i) : e i = a * i + b := rfl
  simpa only [norm, trace, Pi.add_apply, weight, ink, pull_mem, he, sub_eq_add_neg,
    mul_neg, mul_add, add_right_comm (a * _) (a * t) b, add_right_comm (a * _) (-(a * t)) b]
    using hx

theorem no_signs (hL : L.card = 10) (hr : Placed L S D)
    (hu : Signs L u) (hv : Signs S v) (hc : (positive v).card = S.card / 2)
    (hl : Law L S D u v) : False := by
  obtain ⟨i, hi, a, b, ha, he⟩ := normalize hL
  have hn : Normal (pull a b L) := he.symm ▸ normal_seed hi
  have hs {X : Part} {z : Coeffs} (h : Signs X z) :
      Signs (pull a b X) (fun i => z (a * i + b)) :=
    ⟨fun _ h₁ => h.sign _ (pull_mem.mp h₁), fun _ h₁ => h.outside _ (mt pull_mem.mpr h₁)⟩
  refine canonical hn (hr.pullback ha b) (hs hu) (hs hv) ?_ (law_pull hl ha b)
  have hx : positive (fun i => v (a * i + b)) = pull a b (positive v) := by
    ext
    simp [positive, pull_mem]
  rw [hx, pull_card ha, pull_card ha, hc]

end ConductorDescent.Twin
