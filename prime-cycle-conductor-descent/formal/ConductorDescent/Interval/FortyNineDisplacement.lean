module

public import ConductorDescent.Interval.FortyNineExtension
import ConductorDescent.Interval.MotionPrimitive

/-!
# Keeping a nonzero label

If an integral direction is needed, divide it by its
content. A primitive forty-ninth root along this direction
then changes at least one label after seventh powers.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k : ℕ} {f : Place → Label k}

private theorem direction (h : Loose f) (i : Place) (nz : (7 : ℕ) • f i ≠ 0) :
    ∃ v : Place → ℤ, Fits f v ∧ ∃ j, ¬ (7 : ℤ) ∣ v j := by
  obtain ⟨I, _, z, c, fit, eq⟩ := h
  obtain ⟨s, nonzero⟩ : ∃ s, z s i ≠ 0 := by
    by_contra! all
    exact nz (by rw [← eq]; simp [all])
  obtain ⟨w, good, reduced, _⟩ := Motion.reduce (fit s) nonzero
  refine ⟨w, good, ?_⟩
  by_contra! all
  exact (by decide : (7 : ℕ) ≠ 1) (reduced 7 all)

private theorem displace (hk : k ≠ 0) (dv : 7 ∣ k)
    (h : Loose f) (i : Place) (nz : (7 : ℕ) • f i ≠ 0) :
    ∃ u : Place → Label (7 * k), Fits f u ∧ (∀ j, (49 : ℕ) • u j = 0) ∧
      ∃ j, (7 : ℕ) • u j ≠ 0 := by
  obtain ⟨v, fit, j, ne⟩ := direction h i nz
  have big : 49 ∣ 7 * k := Nat.mul_dvd_mul_left 7 dv
  have pos : 7 * k ≠ 0 := mul_ne_zero (by decide) hk
  have prim := root_primitive 49 (by decide)
  let r := read pos (letter_of_dvd big prim.pow_eq_one)
  have pow : (49 : ℕ) • r = 0 := value_injective (by
    rw [value_pow, value_zero]
    exact prim.pow_eq_one)
  have first : Fits f (fun t => v t • r) := by
    simpa using combine (I := Unit) (v := fun _ => v) (fun _ => fit) (fun _ => r)
  refine ⟨_, first, fun j => by rw [smul_comm, pow, smul_zero], j, fun zero => ne ?_⟩
  rw [smul_comm] at zero
  have eq := congrArg value zero
  rw [value_zpow, value_pow, value_zero] at eq
  exact ((prim.pow (by decide) (show 49 = 7 * 7 from rfl)).zpow_eq_one_iff_dvd _).mp eq

theorem displacement (hk : k ≠ 0) (dv : 7 ∣ k) (h : Loose f) (active : ∃ i, f i ≠ 0) :
    ∃ u : Place → Label (7 * k), Fits f u ∧
      (∀ i, (49 : ℕ) • u i = (7 : ℕ) • includeLabels hk (f i)) ∧
      ∃ i, (7 : ℕ) • u i ≠ includeLabels hk (f i) := by
  by_cases killed : ∀ i, (7 : ℕ) • f i = 0
  · obtain ⟨i, nz⟩ := active
    have fit : Fits f (0 : Place → Label (7 * k)) := by
      change Fits f (fun _ => (0 : Label (7 * k)))
      simpa using combine (I := Empty) (x := f) (v := Empty.elim)
        (fun i => i.elim) (Empty.elim : Empty → Label (7 * k))
    refine ⟨_, fit, fun j => ?_, i, fun zero => nz (value_injective ?_)⟩
    · rw [← map_nsmul, killed, map_zero, Pi.zero_apply, smul_zero]
    rw [Pi.zero_apply, smul_zero] at zero
    rw [← included hk (f i), ← zero, value_zero, value_zero]
  push Not at killed
  obtain ⟨i, nz⟩ := killed
  obtain ⟨u, fit, pow⟩ := extend hk h
  by_cases hit : ∃ i, (7 : ℕ) • u i ≠ includeLabels hk (f i)
  · exact ⟨_, fit, pow, hit⟩
  push Not at hit
  obtain ⟨v, ok, zero, j, pos⟩ := displace hk dv h i nz
  refine ⟨_, fit.add ok, fun t => ?_, j, fun eq => pos ?_⟩
  · rw [Pi.add_apply, smul_add, pow, zero, add_zero]
  rw [Pi.add_apply, smul_add, hit] at eq
  exact add_left_cancel (eq.trans (add_zero _).symm)

end ConductorDescent.Interval.FortyNine
