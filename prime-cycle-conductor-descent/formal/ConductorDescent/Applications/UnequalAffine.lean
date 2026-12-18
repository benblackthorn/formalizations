module

public import ConductorDescent.Applications.UnequalFrame
import ConductorDescent.Applications.TripleCoverage
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# A common affine change of time

Pull back the two signs and all three masks together.
Every directed equation is preserved with the lag
multiplied by the same unit.
-/

public section

namespace ConductorDescent.Unequal

open Triples OddCatalog
open Progression (Coeffs)
open Twin (Signs corr)

/-- Reindex a scalar word together with the masks. -/
@[expose]
def reindex (a b : ZMod 29) (v : Coeffs) : Coeffs := fun i => v (a * i + b)

variable {A X Z : Part} {u v : Coeffs} {a : ZMod 29}

private theorem reindex_ink (a b : ZMod 29) (X : Part) :
    ink (pull a b X) = reindex a b (ink X) := by
  funext i
  simp only [ink, reindex, pull_mem]

private theorem reindex_corr (ha : a ≠ 0) (b : ZMod 29) (u v : Coeffs) (t : ZMod 29) :
    corr (reindex a b u) (reindex a b v) t = corr u v (a * t) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  rw [corr, corr, ← e.sum_comp (fun i => u i * v (i + a * t))]
  have he (i) : e i = a * i + b := rfl
  simp only [reindex, he, mul_add, add_right_comm (a * _) (a * t) b]

private theorem law_pull (h : Law A X Z u v) (ha : a ≠ 0) (b : ZMod 29) :
    Law (pull a b A) (pull a b X) (pull a b Z) (reindex a b u) (reindex a b v) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  refine ⟨(e.sum_comp u).trans h.left, (e.sum_comp v).trans h.right, fun t => ?_⟩
  have he (x : Coeffs) (s : ZMod 29) : Twin.norm x s = corr x x s := rfl
  simpa only [action, he, reindex_ink, reindex_corr ha] using h.equation (a * t)

private theorem signs_pull (h : Signs (A ∪ X)ᶜ u) (a b : ZMod 29) :
    Signs (pull a b A ∪ pull a b X)ᶜ (reindex a b u) := by
  have he (i) : i ∈ (pull a b A ∪ pull a b X)ᶜ ↔ a * i + b ∈ (A ∪ X)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, pull_mem]
  exact ⟨fun i hi => h.sign _ ((he i).mp hi), fun i hi => h.outside _ (mt (he i).mpr hi)⟩

theorem Frame.pullback (h : Frame A X Z u v) (ha : a ≠ 0) (b : ZMod 29) :
    Frame (pull a b A) (pull a b X) (pull a b Z) (reindex a b u) (reindex a b v) := by
  have hd {P Q : Part} (he : Disjoint P Q) : Disjoint (pull a b P) (pull a b Q) :=
    Finset.disjoint_left.mpr fun _ hp hq =>
      Finset.disjoint_left.mp he (pull_mem.mp hp) (pull_mem.mp hq)
  refine ⟨(pull_card ha b A).trans h.anchor, ?_, (pull_card ha b Z).trans h.right,
    hd h.first, hd h.second, ?_, ?_, ?_⟩
  · rw [pull_card ha]
    exact h.size
  · have : Fact (Nat.Prime 29) := ⟨by decide⟩
    intro he
    apply h.unequal
    have hx := congrArg (pull a⁻¹ (-(a⁻¹ * b))) he
    simpa only [pull_twice, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul,
      neg_add_cancel, pull_id] using hx
  · intro t
    simp only [Twin.delta, Twin.corr_sub_right, Twin.corr_sub, reindex_ink, reindex_corr ha]
    simpa only [Twin.delta, Twin.corr_sub_right, Twin.corr_sub] using h.skew (a * t)
  have he (Y : Part) : (pull a b A ∪ pull a b Y)ᶜ = pull a b (A ∪ Y)ᶜ := by
    ext i
    simp only [Finset.mem_compl, pull_mem, Finset.mem_union]
  refine ⟨?_, ?_, signs_pull h.test.first a b, signs_pull h.test.second a b,
    law_pull h.test.law ha b⟩
  · rw [he, pull_card ha, h.test.nineteen]
  rw [he, pull_card ha, pull_card ha, h.test.other]

theorem Frame.canonical (h : Frame A X Z u v) :
    ∃ a b : ZMod 29, a ≠ 0 ∧ Reduced (pull a b A) ∧
      Frame (pull a b A) (pull a b X) (pull a b Z) (reindex a b u) (reindex a b v) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨i, hi, a, b, ha, he⟩ := (show Tiny A from .inr (.inl h.anchor)).cover
  refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, ?_, h.pullback (inv_ne_zero ha) _⟩
  rw [← he, pull_twice, mul_inv_cancel₀ ha, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha,
    one_mul, neg_add_cancel, pull_id]
  exact seed_reduced hi

end ConductorDescent.Unequal
