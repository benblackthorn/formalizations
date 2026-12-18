module

public import ConductorDescent.Applications.LowRows
public import ConductorDescent.Applications.NativeAction
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Changing coordinates on the low digits

A placement can dilate time, multiply all digits by a nonzero
residue, shift the time origin and apply the simultaneous reversal.
It preserves the corrected row counts and the width.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- The four changes of coordinates. -/
@[expose]
def place (u : Word) (a : ZMod 19) (b : ZMod 5) (c : ZMod 19) (s : Bool) : Word :=
  fun i => b * reflect u s (a*(i-c))

private theorem mul_digit {b : ZMod 5} (hb : b ≠ 0) (x d : ZMod 5) :
    b*x = d ↔ x = b⁻¹*d := by
  revert b x d
  decide +kernel

theorem digit_zero {b : ZMod 5} (hb : b ≠ 0) (d : ZMod 5) : b⁻¹*d = 0 ↔ d = 0 := by
  revert b d
  decide +kernel

variable {u : Word} {a : ZMod 19} {b : ZMod 5}

theorem histogram (u : Word) (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool)
    (t : ZMod 19) (d : ZMod 5) :
    hist (place u a b c s) t d = hist u (a*t) (b⁻¹*d) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  rw [← hist_reflect u s, hist, hist, ← e.sum_comp (fun i =>
    if reflect u s (i + a*t) - reflect u s i = b⁻¹*d then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : e i = a*(i-c) := rfl
  simp only [he, place, ← mul_sub, mul_digit hb, add_sub_right_comm i t c, mul_add]

theorem size_place (u : Word) (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool)
    (d : ZMod 5) :
    (sites (place u a b c s) d).card = (sites u (if s then -(b⁻¹*d) else b⁻¹*d)).card := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  have he (i : ZMod 19) : e i = a*(i-c) := rfl
  rw [sites, sites, Finset.card_filter, Finset.card_filter]
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    rw [← e.sum_comp (fun i => if u i = b⁻¹*d then (1 : ℕ) else 0)]
    simp only [he, place, reflect, Bool.false_eq_true, ite_false, mul_digit hb]
  have hn (i : ZMod 19) : (e.trans (Equiv.neg _)) i = -(a*(i-c)) := rfl
  simp only [ite_true]
  rw [← (e.trans (Equiv.neg _)).sum_comp (fun i => if u i = -(b⁻¹*d) then (1 : ℕ) else 0)]
  simp only [hn, place, reflect, ite_true, reverse, mul_digit hb, neg_eq_iff_eq_neg]

theorem placed_good (h : Good u) (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool) :
    Good (place u a b c s) := by
  intro d
  rw [size_place u ha hb]
  have hd := h (if s then -(b⁻¹*d) else b⁻¹*d)
  cases s <;> simpa only [Bool.false_eq_true, ite_false, ite_true, neg_eq_zero,
    digit_zero hb] using hd

theorem placed_wide (h : Wide u) (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod 19) (s : Bool) :
    Wide (place u a b c s) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e (x : ZMod 5) := b * if s then -x else x
  have hi : Function.Injective e := by
    have he : ∀ k : ZMod 5, k ≠ 0 → ∀ f : Bool, ∀ x y : ZMod 5,
        k * (if f then -x else x) = k * (if f then -y else y) → x = y := by decide +kernel
    exact fun x y => he b hb s x y
  refine h.trans_le (Finset.card_le_card_of_injOn e ?_ hi.injOn)
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨(if s then -j else j)/a+c, Finset.mem_univ _, ?_⟩
  rw [place, add_sub_cancel_right, mul_div_cancel₀ _ ha]
  cases s <;> simp [reflect, reverse, e]

end ConductorDescent.Nineteen.Low
