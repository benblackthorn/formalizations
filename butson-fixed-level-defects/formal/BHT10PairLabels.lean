module

public import BHT10PairClock
import Mathlib.Tactic.Ring

public section

/- Explicit checked inverse at the original pair labels, not just a count. -/
noncomputable section
open scoped Classical

namespace BHT10.Physical

variable {K : Type*} [Field K]

/-- Addresses of individual diagonal sites, triple positions and points on regular rays. -/
abbrev Address (K : Type*) [Field K] :=
  K ⊕ (NZ K × Fin 3) ⊕ (Slope K × NZ K)

/-- Convert a case label and its parameters into the original pair of coordinates. -/
@[expose] def put : Address K → K × K
  | .inl j => (j, j)
  | .inr (.inl (j, i)) => arm j i
  | .inr (.inr (r, j)) => (j.val, r.val * j.val)

/-- Classify a coordinate pair and recover its diagonal, triple or ray parameters. -/
def read (h2 : (2 : K) ≠ 0) (x : K × K) : Address K :=
  if hd : x.2 = x.1 then .inl x.1
  else if hk : x.2 = 0 then
    .inr (.inl (⟨x.1, fun h => hd (hk.trans h.symm)⟩, 0))
  else if hj : x.1 = 0 then
    .inr (.inl (⟨x.2 / 2, div_ne_zero hk h2⟩, 1))
  else if he : x.2 = 2 * x.1 then
    .inr (.inl (⟨-x.1, neg_ne_zero.mpr hj⟩, 2))
  else
    .inr (.inr (⟨x.2 / x.1, div_ne_zero hk hj,
      fun h => hd (((div_eq_iff hj).1 h).trans (one_mul x.1)),
      fun h => he ((div_eq_iff hj).1 h)⟩, ⟨x.1, hj⟩))

theorem put_read (h2 : (2 : K) ≠ 0) (x : K × K) : put (read h2 x) = x := by
  rcases x with ⟨j, k⟩
  by_cases hd : k = j
  · subst k
    simp [read, put]
  by_cases hk : k = 0
  · subst k
    simp [read, put, hd, arm]
  by_cases hj : j = 0
  · subst j
    simp only [read, dite_eq_right hd, dite_true, put]
    change ((0 : K), 2 * (k / 2)) = (0, k)
    rw [mul_comm, div_mul_cancel₀ _ h2]
  by_cases he : k = 2 * j
  · simp only [read, dite_eq_right hd, dite_eq_right hk, dite_eq_right hj, dite_eq_left he, put]
    change (-(-j), 2 * -(-j)) = (j, k)
    rw [neg_neg, he]
  simp only [read, dite_eq_right hd, dite_eq_right hk, dite_eq_right hj, dite_eq_right he, put,
    div_mul_cancel₀ _ hj]

private theorem not_double_self {j : K} (hj : j ≠ 0) : 2 * j ≠ j := by
  intro h
  apply hj
  calc
    j = 2 * j - j := by ring
    _ = 0 := by rw [h, sub_self]

private theorem read_arm (h2 : (2 : K) ≠ 0) (j : NZ K) (i : Fin 3) :
    read h2 (arm j i) = .inr (.inl (j, i)) := by
  have hj := j.property
  have hk := mul_ne_zero h2 hj
  have hn := neg_ne_zero.mpr hj
  have hn' := mul_ne_zero h2 hn
  fin_cases i
  · change read h2 (j.val, 0) = .inr (.inl (j, 0))
    simp only [read, dite_eq_right (Ne.symm hj), dite_true]
  · change read h2 (0, 2 * j.val) = .inr (.inl (j, 1))
    simp only [read, dite_eq_right hk, dite_true]
    apply congrArg (fun a : NZ K => (.inr (.inl (a, 1)) : Address K))
    exact Subtype.ext (mul_div_cancel_left₀ j.val h2)
  · change read h2 (-j.val, 2 * (-j.val)) = .inr (.inl (j, 2))
    simp only [read, dite_eq_right (not_double_self hn), dite_eq_right hn', dite_eq_right hn,
      dite_true]
    apply congrArg (fun a : NZ K => (.inr (.inl (a, 2)) : Address K))
    exact Subtype.ext (neg_neg j.val)

private theorem read_ray (h2 : (2 : K) ≠ 0) (r : Slope K) (j : NZ K) :
    read h2 (j.val, r.val * j.val) = .inr (.inr (r, j)) := by
  have hj := j.property
  have hd : r.val * j.val ≠ j.val :=
    fun e => r.property.2.1 (mul_right_cancel₀ hj (e.trans (one_mul _).symm))
  have he : r.val * j.val ≠ 2 * j.val :=
    fun e => r.property.2.2 (mul_right_cancel₀ hj e)
  simp only [read, dite_eq_right hd, dite_eq_right (mul_ne_zero r.property.1 hj),
    dite_eq_right hj, dite_eq_right he]
  apply congrArg (fun q : Slope K => (.inr (.inr (q, j)) : Address K))
  exact Subtype.ext (mul_div_cancel_right₀ r.val hj)

theorem read_put (h2 : (2 : K) ≠ 0) (a : Address K) : read h2 (put a) = a := by
  rcases a with j | (⟨j, i⟩ | ⟨r, j⟩)
  · simp [put, read]
  · exact read_arm h2 j i
  · exact read_ray h2 r j

/-- Fix diagonal points, advance a position in a triple, or multiply along a ray. -/
@[expose] def advance (h2 : (2 : K) ≠ 0) : Address K → Address K
  | .inl j => .inl j
  | .inr (.inl (j, i)) => .inr (.inl (j, i + 1))
  | .inr (.inr (r, j)) =>
    .inr (.inr (r, ⟨(scaleOf h2 r).val * j.val,
      mul_ne_zero (scaleOf h2 r).property.1 j.property⟩))

theorem conjugate (h2 : (2 : K) ≠ 0) (a : Address K) :
    T (put a) = put (advance h2 a) := by
  rcases a with j | (⟨j, i⟩ | ⟨r, j⟩)
  · exact fixed j
  · exact arm_step h2 j i
  · apply ray_step j.property r.property.1 (scaleOf h2 r).property.1
    change (2 / r.val - 1 + 1) * r.val = 2
    rw [sub_add_cancel, div_mul_cancel₀ _ r.property.1]

theorem address_step (h2 : (2 : K) ≠ 0) (x : K × K) :
    read h2 (T x) = advance h2 (read h2 x) := by
  have h := conjugate h2 (read h2 x)
  rw [put_read] at h
  rw [h, read_put]

theorem oddPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have e := ZMod.val_natCast_of_lt hp
  simp [h] at e

end BHT10.Physical
