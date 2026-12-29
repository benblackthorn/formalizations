module

public import BHP3CubicProducts
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.Rat

/- Arithmetic for the paired cubic argument.
   No irreducibility transfer to the cyclotomic field or Galois claim. -/
namespace BHP3CRT.Cubic

/-- Monic cubic for twice the roots of the generic cubic. -/
@[expose] public def scaled {R : Type*} [CommRing R] (t x : R) : R :=
  x^3 - (t+t^2)*x^2 - 2*(t+t^2)*x + 8*t^3

public theorem scaled_at_double {R : Type*} [CommRing R] (t x : R) :
    scaled t (2*x) = 4 * generic2 t x := by
  unfold scaled generic2
  ring

private theorem bezout {R : Type*} [CommRing R] [Nontrivial R]
    (h11 : (11 : R) = 0) (x : R) (hfrob : x^11 = x) :
    scaled 3 x ≠ 0 := by
  intro hx
  have hf : x^3 - x^2 - 2*x - 4 = 0 := by
    calc
      _ = scaled 3 x - 11*(20-x^2-2*x) := by unfold scaled; ring
      _ = 0 := by rw [hx, h11]; ring
  have hh : x^2 - 3*x - 8 = 0 := by
    calc
      _ = (x^8+x^7+3*x^6+9*x^5+19*x^4+49*x^3+123*x^2+297*x+739) *
            (x^3-x^2-2*x-4) + 11*(166*x^2+242*x+268) - (x^11-x) := by ring
      _ = 0 := by rw [hf, h11, hfrob]; ring
  have hv : x + 1 = 0 := by
    calc
      _ = (x^3-x^2-2*x-4) - (x+2)*(x^2-3*x-8) - 11*(x+1) := by ring
      _ = 0 := by rw [hf, hh, h11]; ring
  apply one_ne_zero (α := R)
  calc
    (1 : R) = 3*((x-4)*(x+1)-(x^2-3*x-8)) - 11 := by ring
    _ = 0 := by rw [hv, hh, h11]; ring

public theorem residue_phi : phi (3 : ZMod 11) = 0 := by
  unfold phi
  decide

public theorem residue_no_root (x : ZMod 11) : scaled 3 x ≠ 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact bezout (by decide) x (ZMod.pow_card (p := 11) x)

section Disc

variable {K : Type*} [Field K] [CharZero K]

/-- Discriminant formula for X³ + aX² + bX + c. -/
@[expose] public def disc3 (a b c : K) : K :=
  a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c

/-- Discriminant of the generic monic cubic at parameter `t`. -/
@[expose] public def genericDisc (t : K) : K :=
  disc3 (-(t+t^2)/2) (-(t+t^2)/2) (t^3)

omit [CharZero K] in
public theorem fifth_eq {t : K} (h : phi t = 0) : t^5 = 1 := by
  calc
    _ = 1 + (t-1)*phi t := by unfold phi; ring
    _ = 1 := by rw [h, mul_zero, add_zero]

omit [CharZero K] in
private theorem real_trace {t : K} (h : phi t = 0) :
    (t+t^4)^2 + (t+t^4) - 1 = 0 := by
  calc
    _ = phi t + (t^5-1)*(2+t^3) := by unfold phi; ring
    _ = 0 := by rw [h, fifth_eq h]; ring

public theorem disc_factor {t : K} (h : phi t = 0) :
    16 * genericDisc t = (t^3)^2 * (67*(t+t^4)-299) := by
  let s := t+t^2
  let r := t^3
  let u := t+t^4
  have hs : s^2 = (2+u)*r := by
    calc
      _ = (2+u)*r + t^2*(1-t^5) := by unfold s u r; ring
      _ = _ := by rw [fifth_eq h]; ring
  have hr : s*(1+r) = -r := by
    calc
      _ = -r + phi t + (t^5-1) := by unfold s r phi; ring
      _ = _ := by rw [h, fifth_eq h]; ring
  have hu : u^2 + u - 1 = 0 := real_trace h
  calc
    _ = (s^2)^2 + 8*s^2*(s*(1+r)) + 72*s^2*r - 432*r^2 := by
      unfold genericDisc disc3 s r
      ring
    _ = r^2 * (67*u-299) + r^2 * (u^2+u-1) := by rw [hs, hr]; ring
    _ = _ := by rw [hu, mul_zero, add_zero]

public theorem disc_product {t : K} (h : phi t = 0) :
    (16 * genericDisc t) * (16 * genericDisc (t^2)) =
      (t^3 * (t^2)^3)^2 * 104945 := by
  have h2 : phi (t^2) = 0 := by
    calc
      _ = phi t + (t^5-1)*(t^3+t) := by unfold phi; ring
      _ = 0 := by rw [h, fifth_eq h]; ring
  have hc : t^2 + (t^2)^4 = -1 - (t+t^4) := by
    calc
      _ = -1 - (t+t^4) + phi t + (t^5-1)*t^3 := by unfold phi; ring
      _ = _ := by rw [h, fifth_eq h]; ring
  rw [disc_factor h, disc_factor h2, hc]
  calc
    _ = (t^3 * (t^2)^3)^2 *
        (104945 - 4489*((t+t^4)^2+(t+t^4)-1)) := by ring
    _ = _ := by rw [real_trace h]; ring

end Disc

private theorem between {m n : ℕ} (lo : m*m < n) (hi : n < (m+1)*(m+1))
    (q : ℚ) : q^2 ≠ (n : ℚ) := by
  intro h
  have e := congrArg Rat.num h
  rw [Rat.num_pow, Rat.num_natCast] at e
  have en := congrArg Int.natAbs e
  rw [Int.natAbs_pow, pow_two] at en
  change q.num.natAbs * q.num.natAbs = n at en
  rcases le_or_gt q.num.natAbs m with hq | hq
  · exact (ne_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hq hq) lo)) en
  · have hq' : m+1 ≤ q.num.natAbs := hq
    exact (ne_of_lt (lt_of_lt_of_le hi (Nat.mul_le_mul hq' hq'))) en.symm

public theorem rational_obstruction (q : ℚ) :
    q^2 ≠ 104945 ∧ 5*q^2 ≠ 104945 := by
  have h := between (m := 323) (n := 104945) (by decide) (by decide) q
  have e := between (m := 144) (n := 20989) (by decide) (by decide) q
  constructor
  · exact h
  · intro hq
    apply e
    apply mul_left_cancel₀ (show (5 : ℚ) ≠ 0 by decide)
    exact hq.trans (by norm_num)

end BHP3CRT.Cubic
