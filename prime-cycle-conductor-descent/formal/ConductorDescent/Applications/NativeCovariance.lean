module

public import ConductorDescent.Applications.NativeAction
public import ConductorDescent.Applications.NativeMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Recovering the shift and multiplier

The zero class is centred before placement, so its sum afterwards
is three times the shift. The first moment changes by the inverse
time multiplier and the specified change of digit bin.
-/

public section

namespace ConductorDescent.Nineteen

variable {u v : Word} {a : ZMod 19}

theorem first_place (u : Word) (ha : a ≠ 0) (c : ZMod 19) (b s : Bool) (d : ZMod 5) :
    a * moment (place u a c b s) 1 d = moment u 1 (undo b d) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [moment, moment, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ a ha)
    (fun t => t ^ 1 * (hist u t (undo b d) : ZMod 19))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hist_place u ha, pow_one, pow_one, ← mul_assoc]
  rfl

theorem centre_place (h : Flat u) (h0 : centre u 0 = 0)
    (ha : a ≠ 0) (c : ZMod 19) (b s : Bool) : centre (place u a c b s) 0 = 3*c := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  let e := (Equiv.subRight c).trans (Equiv.mulLeft₀ a ha)
  have hs : (sites (place u a c b s) 0).card = 3 := by
    have hh := h.place ha c b s 0
    rw [ite_eq_left rfl] at hh
    omega
  have hz : ∑ i ∈ sites (place u a c b s) 0, a*(i-c) = 0 := by
    have ht := reflect_centre h0 s
    rw [centre, sites, Finset.sum_filter, ← e.sum_comp] at ht
    rw [sites, Finset.sum_filter]
    have he (i) : e i = a*(i-c) := rfl
    simp only [he] at ht
    simp only [place, letter_eq, show undo b 0 = 0 by cases b <;> decide]
    exact ht
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs,
    Nat.cast_ofNat] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)

theorem Paired.undo_placement {c d : ZMod 19} {b s r : Bool}
    (h : Paired (place u a c b s) (place v a d b r)) (ha : a ≠ 0) :
    Paired u v := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  intro t ht k
  have hh := h (t/a) (div_ne_zero ht ha) (letter b k)
  rw [hist_place u ha, hist_place v ha, mul_neg, mul_div_cancel₀ _ ha, undo_letter] at hh
  simp only [(by decide : ∀ b k, letter b k = 0 ↔ k = 0)] at hh
  exact hh

end ConductorDescent.Nineteen
