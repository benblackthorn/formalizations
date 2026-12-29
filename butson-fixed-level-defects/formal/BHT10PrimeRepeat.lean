module

public import BHT10PairLabels
import Mathlib.Tactic.Ring

public section

/- The actual phase e(j) = a j - b π(j). Only p ≥ 5 is used to
   guarantee a nontrivial collision at every nonzero pair of parameters. -/
noncomputable section

namespace BHT10.Rational

variable {p : ℕ} [Fact p.Prime]

/-- Exponent `aj-b/j` of a mixed row pair with inversion sending zero to zero. -/
@[expose] def expo (a b j : ZMod p) : ZMod p := a*j - b*j⁻¹

theorem left_inj {a : ZMod p} (h : a ≠ 0) : Function.Injective (expo a 0) := by
  intro j k e
  simp only [expo, zero_mul, sub_zero] at e
  exact mul_left_cancel₀ h e

theorem right_inj {b : ZMod p} (h : b ≠ 0) : Function.Injective (expo 0 b) := by
  intro j k e
  simp only [expo, zero_mul, zero_sub, neg_inj] at e
  simpa only [inv_inv] using congrArg (fun z : ZMod p => z⁻¹) (mul_left_cancel₀ h e)

private theorem escape (hp : 5 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ∃ j : ZMod p, j ≠ 0 ∧ a*j*j ≠ -b := by
  by_cases h : a = -b
  · have four : (4 : ZMod p) ≠ 1 := by
      intro e
      have k := ZMod.val_natCast_of_lt (show 4 < p by omega)
      have l := ZMod.val_natCast_of_lt (show 1 < p by omega)
      have m : ((4 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using e
      rw [m, l] at k
      omega
    refine ⟨2, Physical.oddPrime (by omega), ?_⟩
    intro e
    apply four
    apply mul_left_cancel₀ ha
    calc
      a*4 = a*2*2 := by ring
      _ = a*1 := by rw [e, mul_one, h]
  · exact ⟨1, one_ne_zero, by simpa using h⟩

theorem repeated (hp : 5 ≤ p) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ Function.Injective (expo a b) := by
  obtain ⟨x,hx,e⟩ := escape hp ha b
  let y := -b / (a*x)
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) (mul_ne_zero ha hx)
  have k : a*x*y = -b := by
    unfold y
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero ha hx)]
  have hit : expo a b x = expo a b y := by
    have h₁ : -b*x⁻¹ = a*y := by
      rw [← k, mul_right_comm a x y, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    have h₂ : -b*y⁻¹ = a*x := by
      rw [← k, mul_assoc, mul_inv_cancel₀ hy, mul_one]
    rw [expo, expo, sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← neg_mul, h₁, h₂,
      add_comm]
  intro inj
  exact e (by rw [← inj hit] at k; exact k)

theorem lone (hp : 2 < p) {j : ZMod p} (hj : j ≠ 0) (u : ZMod p) :
    expo 1 (-(j^2)) u = expo 1 (-(j^2)) j → u = j := by
  have atj : expo 1 (-(j^2)) j = 2*j := by
    rw [expo, one_mul, neg_mul, pow_two, mul_assoc, mul_inv_cancel₀ hj, mul_one]
    ring
  intro e
  rw [atj] at e
  have hu : u ≠ 0 := by
    intro z
    apply mul_ne_zero (Physical.oddPrime hp) hj
    rw [← e, z]
    simp [expo]
  have w := congrArg (fun y => y*u) e
  change (1*u - -(j^2)*u⁻¹)*u = 2*j*u at w
  rw [one_mul, sub_mul, mul_assoc (-(j^2)), inv_mul_cancel₀ hu, mul_one] at w
  have t : (u-j)*(u-j) = 0 := by
    calc
      _ = u*u - -(j^2) - 2*j*u := by ring
      _ = 0 := sub_eq_zero.mpr w
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).elim id id)

end BHT10.Rational
