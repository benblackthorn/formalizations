module

public import ConductorDescent.Support.Nineteen.TraceCapacity
import ConductorDescent.Boundary.Conjugation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An even correction is determined by the identity phases
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair)

variable {k : ℕ} {A B : Row} {z η θ : ℂ}

/-- Contribution of an identity phase, before multiplication by two. -/
@[expose]
noncomputable def identityPhaseTerm (A : Row) (z : ℂ) : ℤ :=
  if z = 1 then if rowSum A = 1 then 1 else -1 else 0

private theorem trace_error [NeZero k] (least : 5 = k.minFac) (a : Signed A)
    (hz : z ∈ roots k) :
    let t := (rowSum A * (normalizedTrace k z + normalizedTrace k (star z))).re
    (-1 / 2) ≤ t - 2 * identityPhaseTerm A z ∧ t - 2 * identityPhaseTerm A z ≤ 1 / 2 := by
  intro t
  unfold t identityPhaseTerm
  by_cases eq : z = 1
  · rw [eq,star_one,show normalizedTrace k 1 = 1 from root_unit_mean_one k]
    rcases a with e | e <;> norm_num [e]
  have ne : star z ≠ 1 := fun h => eq (by rw [← star_star z,h,star_one])
  obtain ⟨l,r⟩ := unit_interval least hz eq
  obtain ⟨p,q⟩ := unit_interval least (star_letter hz) ne
  rw [ite_eq_right eq]
  rcases a with e | e <;>
    simp only [e,neg_mul,one_mul,Complex.neg_re,Complex.add_re,Int.cast_zero,
      mul_zero,sub_zero] <;> constructor <;> linarith

private theorem round_even {x y : ℝ} {a b : ℤ} {s n : ℕ}
    (X : -1 / 2 ≤ x - 2 * a ∧ x - 2 * a ≤ 1 / 2)
    (Y : -1 / 2 ≤ y - 2 * b ∧ y - 2 * b ≤ 1 / 2)
    (e : 2 * (n : ℝ) = 2 * (s : ℝ) + x + y) :
    (n : ℤ) = s + a + b := by
  have l : 2 * ((s : ℤ) + a + b) - 1 ≤ 2 * (n : ℤ) := by
    have t : 2 * ((s : ℝ) + a + b) - 1 ≤ 2 * (n : ℝ) := by linarith [X.1,Y.1]
    exact_mod_cast t
  have r : 2 * (n : ℤ) ≤ 2 * ((s : ℤ) + a + b) + 1 := by
    have t : 2 * (n : ℝ) ≤ 2 * ((s : ℝ) + a + b) + 1 := by linarith [X.2,Y.2]
    exact_mod_cast t
  omega

theorem even_correction [NeZero k] {n s : ℕ} (least : 5 = k.minFac)
    (a : Signed A) (b : Signed B) (ha : η ∈ roots k) (hb : θ ∈ roots k)
    (even : 2 ∣ n) (e : (n : ℂ) = 2 * s + rowSum A * (η + star η) +
      rowSum B * (θ + star θ)) :
    rowSum A * (η + star η) + rowSum B * (θ + star θ) =
      2 * ((identityPhaseTerm A η : ℂ) + identityPhaseTerm B θ) := by
  obtain ⟨m,rfl⟩ := even
  have base : Traced k (2 * s) (2 * s) := by
    simpa using Traced.nat (k := k) (2 * s)
  have eq := (Traced.nat _).same
    ((base.add ((Traced.pair ha).mul_sign a)).add ((Traced.pair hb).mul_sign b)) e
  have re := congrArg Complex.re eq
  rw [Complex.natCast_re,Nat.cast_mul,Nat.cast_ofNat,Complex.add_re,Complex.add_re,
    show ((2 : ℂ) * s).re = 2 * (s : ℝ) by simp] at re
  have hit := round_even (trace_error least a ha) (trace_error least b hb) re
  have cast : (m : ℂ) = s + (identityPhaseTerm A η : ℂ) + identityPhaseTerm B θ := by
    exact_mod_cast hit
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  linear_combination 2 * cast - e

end Order19

end ConductorDescent.Statements
