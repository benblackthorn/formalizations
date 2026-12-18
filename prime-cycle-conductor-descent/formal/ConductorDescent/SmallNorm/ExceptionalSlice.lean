module

public import ConductorDescent.SmallNorm.PuncturedCycles
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.FourPowers
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.SevenCompletion
import ConductorDescent.Interval.TriangleShortage

/-!
# An exceptional slice of fifteenth roots

A singleton missing in a slice of at most ten terms can be completed
at its two companions on a triangle. Both must lie on pentagons and
the remaining length is at most two.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles

variable {a z : ℂ} {X : Multiset ℂ}

/-- The sole possible exception to splitting up to length fifteen. -/
@[expose]
noncomputable def exceptional (a : ℂ) : Multiset ℂ :=
  puncture 7 a + punctures 5 (puncture 3 a)

theorem exceptional_card (a : ℂ) : (exceptional a).card = 14 := by
  rw [exceptional, Multiset.card_add, punctures_card (by decide), puncture_card (by decide),
    puncture_card (by decide)]

theorem scale_puncture {p : ℕ} (pp : p.Prime) (b a : ℂ) :
    (puncture p a).map (b * ·) = puncture p (b * a) := by
  apply (Multiset.cons_inj_right (b * a)).mp
  rw [← Multiset.map_cons, recover_puncture pp, recover_puncture pp]
  simp only [cycleBag, rowBag, Multiset.map_map, Function.comp_def, mul_assoc]

theorem punctured_triangle (a : ℂ) :
    puncture 3 a = a * root 3 ::ₘ a * root 3 ^ 2 ::ₘ 0 := by
  apply (Multiset.cons_inj_right a).mp
  rw [recover_puncture (by decide), triangle]

theorem scale_pair (b a : ℂ) :
    (punctures 5 (puncture 3 a)).map (b * ·) = punctures 5 (puncture 3 (b * a)) := by
  simp only [punctured_triangle, punctures_cons, Multiset.map_add, scale_puncture (by decide :
    Nat.Prime 5), mul_assoc]
  simp [punctures]

private theorem pentagon_at (cyc : Cycles 15 X) (absent : a ∉ X) (hit : z ∈ X)
    (nz : z ≠ 0) (cube : z ^ 3 = a ^ 3) :
    ∃ Y, Cycles 15 Y ∧ X = cycleBag 5 z + Y := by
  obtain ⟨p, pp, pd, b, hb, Y, rest, eq, inside⟩ := containing cyc hit
  have nb := letter_ne_zero (by decide : 15 ≠ 0) hb
  have alt := pp.dvd_mul.mp (show p ∣ 3 * 5 from pd)
  rcases alt with three | five
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp three
    apply (absent _).elim
    rw [eq]
    exact Multiset.mem_add.mpr (.inl (cycle_mem pp nb (cube.symm.trans (cycle_power pp inside))))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp five
  exact ⟨Y, rest, by rw [eq, Eight.cycle_by_power pp nz nb (cycle_power pp inside)]⟩

private theorem pentagons {u v : ℂ} (cyc : Cycles 15 X) (letters : AllLetters 15 X)
    (absent : a ∉ X) (size : X.card ≤ 12) (zero : X.sum = 0)
    (left : u ∈ X) (right : v ∈ X) (ne : u ≠ v) (cu : u ^ 3 = a ^ 3)
    (cv : v ^ 3 = a ^ 3) : X = cycleBag 5 u + cycleBag 5 v := by
  have nu := letter_ne_zero (by decide : 15 ≠ 0) (letters _ left)
  have nv := letter_ne_zero (by decide : 15 ≠ 0) (letters _ right)
  obtain ⟨Y, rest, eq⟩ := pentagon_at cyc absent left nu cu
  rw [eq, Multiset.mem_add] at right
  have hit : v ∈ Y := right.resolve_left fun h => ne (Interval.equal_powers
    (by decide : Nat.Coprime 3 5) (by decide) (cu.trans cv.symm) (cycle_power (by decide) h).symm)
  obtain ⟨Z, _, out⟩ := pentagon_at rest
    (fun h => absent (by rw [eq]; exact Multiset.mem_add.mpr (.inr h))) hit nv cv
  rw [eq, out, Multiset.sum_add, Multiset.sum_add, cycle_sum (by decide), cycle_sum (by decide),
    zero_add, zero_add] at zero
  rw [eq, out, Multiset.card_add, Multiset.card_add, card_cycleBag, card_cycleBag] at size
  have small := vanishing_length (by decide : Odd 15) (X := Z)
    (fun z hz => letters z (by rw [eq, out]; simp [hz])) zero
  rw [eq, out, Multiset.card_eq_zero.mp (show Z.card = 0 by omega), add_zero]

theorem missing_fifteen (ha : a ∈ roots 15) (letters : AllLetters 15 X) (size : X.card ≤ 10)
    (sum : X.sum = a) (miss : a ∉ X) : X = punctures 5 (puncture 3 a) := by
  let u := a * root 3
  let v := a * root 3 ^ 2
  let Y := u ::ₘ v ::ₘ X
  have nz := letter_ne_zero (by decide : 15 ≠ 0) ha
  have h := root_primitive 3 (by decide)
  have hu : u ≠ a := fun e => h.ne_one (by decide) (mul_left_cancel₀ nz
    (e.trans (mul_one a).symm))
  have hv : v ≠ a := fun e => (by decide : (2 : ℕ) ≠ 0) (h.pow_inj (by decide : 2 < 3)
    (by decide : 0 < 3) ((mul_left_cancel₀ nz (e.trans (mul_one a).symm)).trans
      (pow_zero _).symm))
  have neq : u ≠ v := fun e => (by decide : (1 : ℕ) ≠ 2) (h.pow_inj (by decide : 1 < 3)
    (by decide : 2 < 3) ((pow_one _).trans (mul_left_cancel₀ nz e)))
  have rootK : root 3 ∈ roots 15 := letter_of_dvd (by decide : 3 ∣ 15) h.pow_eq_one
  have ok : AllLetters 15 Y := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact Interval.root_mul ha rootK
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact Interval.root_mul ha (letter_pow rootK)
    · exact letters z hz
  have van : Y.sum = 0 := by
    have eq := cycle_sum (by decide : Nat.Prime 3) a
    rw [triangle] at eq
    simp only [Y, u, v, Multiset.sum_cons, sum]
    simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero, zero_add,
      add_comm, add_left_comm, add_assoc] using eq
  have cu : u ^ 3 = a ^ 3 := by
    dsimp only [u]
    rw [mul_pow, h.pow_eq_one, mul_one]
  have cv : v ^ 3 = a ^ 3 := by
    dsimp only [v]
    rw [mul_pow, pow_right_comm (root 3), h.pow_eq_one, one_pow, mul_one]
  have eq := pentagons (fifteen_split ok van) ok (a := a)
    (by simp [Y, miss, Ne.symm hu, Ne.symm hv]) (by simp [Y]; omega)
    van (by simp [Y]) (by simp [Y]) neq cu cv
  change u ::ₘ v ::ₘ X = _ at eq
  rw [← recover_puncture (by decide) u, ← recover_puncture (by decide) v,
    Multiset.cons_add, Multiset.add_cons, Multiset.cons_inj_right, Multiset.cons_inj_right] at eq
  rw [eq, punctured_triangle, punctures_cons, punctures_cons]
  simp [punctures, u, v]

end ConductorDescent.SmallNorm
