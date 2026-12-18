module

public import ConductorDescent.Applications.LowPlacement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Undoing a low-digit placement

The sum of the zero sites determines the shift because their
number is strictly between zero and nineteen. Matching histograms
with common time and digit multipliers can then be read back in
the original coordinates.
-/

public section

namespace ConductorDescent.Nineteen.Low

variable {u v : Word} {a c d : ZMod 19} {b : ZMod 5} {s r : Bool}

theorem zero_card (u : Word) (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool) :
    (sites (place u a b c s) 0).card = (sites u 0).card := by
  rw [size_place u ha hb]
  simp

theorem placed_centre (hu : centre u 0 = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (c : ZMod 19) (s : Bool) :
    centre (place u a b c s) 0 = (sites (place u a b c s) 0).card * c := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  have hz : ∑ i ∈ sites (place u a b c s) 0, a*(i-c) = 0 := by
    have ht := reflect_centre hu s
    rw [centre, sites, Finset.sum_filter, ← e.sum_comp] at ht
    rw [sites, Finset.sum_filter]
    have he (i) : e i = a*(i-c) := rfl
    have hd (x : ZMod 5) : b*x = 0 ↔ x = 0 := by
      revert b x
      decide
    simp only [he] at ht
    simp only [place, hd]
    exact ht
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)

theorem placement_eq (hu : Good u) (hw : Wide u) (hc : centre u 0 = 0) (hd : centre v 0 = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (he : place u a b c s = place v a b d r) :
    c = d ∧ reflect u s = reflect v r := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hs : (↑(sites (place u a b c s) 0).card : ZMod 19) ≠ 0 := by
    obtain ⟨hp, hl⟩ := zero_size hu hw
    rw [zero_card u ha hb]
    intro hn
    have hj := congrArg ZMod.val hn
    rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at hj
    omega
  have hcd : c = d := by
    apply mul_left_cancel₀ hs
    rw [← placed_centre hc ha hb, he, placed_centre hd ha hb]
  subst d
  refine ⟨rfl, ?_⟩
  funext j
  have h := congrFun he (j/a+c)
  have ht : ∀ k : ZMod 5, k ≠ 0 → ∀ x y : ZMod 5, k*x = k*y → x = y := by decide
  simp only [place, add_sub_cancel_right, mul_div_cancel₀ _ ha] at h
  exact ht b hb _ _ h

theorem Coupled.restore (h : Coupled (place u a b c s) (place v a b d r))
    (ha : a ≠ 0) (hb : b ≠ 0) : Coupled u v := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  intro t ht k
  have he := h (t/a) (div_ne_zero ht ha) (b*k)
  have hm : ∀ z : ZMod 5, z ≠ 0 → ∀ y, z⁻¹*(z*y) = y ∧ (z*y = 0 ↔ y = 0) := by
    decide +kernel
  rw [histogram u ha hb, histogram v ha hb, mul_neg, mul_div_cancel₀ _ ha, (hm b hb k).1] at he
  simpa only [(hm b hb k).2] using he

end ConductorDescent.Nineteen.Low
