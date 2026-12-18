module

public import Mathlib.Tactic.Linarith

/-!
# Two odd multiples of five from six small integers
-/

public section

namespace ConductorDescent.Interval.Small.Signs

variable {a b c d e f : ℤ}

private theorem small (s : a + b + c = 0) (bound : a ^ 2 + b ^ 2 + c ^ 2 ≤ 20) :
    -3 ≤ b ∧ b ≤ 3 ∧ a * c ≤ 3 := by
  have sq : 3 * b ^ 2 ≤ 40 := by
    nlinarith [sq_nonneg (a - c), congrArg (fun x : ℤ => x ^ 2) (show b = -(a+c) by omega)]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! bad; nlinarith
  · by_contra! bad; nlinarith
  nlinarith [sq_nonneg (a - c), congrArg (fun x : ℤ => x ^ 2) (show b = -(a+c) by omega)]

private theorem ends (s : a + b + c = 0) (bound : a ^ 2 + b ^ 2 + c ^ 2 ≤ 20) :
    (-3 ≤ a ∧ a ≤ 3) ∧ (-3 ≤ c ∧ c ≤ 3) := by
  have l := small (a := b) (b := a) (c := c) (by omega) (by linarith)
  have r := small (a := b) (b := c) (c := a) (by omega) (by linarith)
  omega

private theorem product (u : -3 ≤ b ∧ b ≤ 3) (v : -3 ≤ d ∧ d ≤ 3)
    (w : -3 ≤ f ∧ f ≤ 3) (p : b % 2 = (-(d + f)) % 2)
    (eq : d * f - b ^ 2 = -5) : b ^ 2 = 4 ∧ d + f = 0 := by
  have h : ∀ i j k : Fin 7,
      let x := (i.val : ℤ) - 3
      let y := (j.val : ℤ) - 3
      let z := (k.val : ℤ) - 3
      x % 2 = (-(y + z)) % 2 → y * z - x ^ 2 = -5 → x ^ 2 = 4 ∧ y + z = 0 := by
    decide +kernel
  have hh := h ⟨(b + 3).toNat, by omega⟩ ⟨(d + 3).toNat, by omega⟩ ⟨(f + 3).toNat, by omega⟩
  dsimp only at hh
  rw [show ((b + 3).toNat : ℤ) - 3 = b by omega,
    show ((d + 3).toNat : ℤ) - 3 = d by omega,
    show ((f + 3).toNat : ℤ) - 3 = f by omega] at hh
  exact hh p eq

private theorem mod_two (p : b % 2 = e % 2)
    (s : d + e + f = 0) (other : e % 2 ≠ 0 ∨ (d % 2 = 1 ∧ f % 2 = 1)) :
    (d * f - b ^ 2) % 2 = 1 := by
  rw [sq, Int.sub_emod, Int.mul_emod, Int.mul_emod b]
  rcases show d % 2 = 0 ∨ d % 2 = 1 by omega with h | h <;>
    rcases show b % 2 = 0 ∨ b % 2 = 1 by omega with u | u <;> rw [h, u] <;> omega

theorem twenty (left : a + b + c = 0) (right : d + e + f = 0)
    (bound : a ^ 2 + b ^ 2 + c ^ 2 + (d ^ 2 + e ^ 2 + f ^ 2) = 20)
    (p : b % 2 = e % 2) (other : e % 2 ≠ 0 ∨ (d % 2 = 1 ∧ f % 2 = 1))
    (dv : 5 ∣ d * f - b ^ 2) : False := by
  have l : a ^ 2 + b ^ 2 + c ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg d, sq_nonneg e, sq_nonneg f]
  have r : d ^ 2 + e ^ 2 + f ^ 2 ≤ 20 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  obtain ⟨bl, bu, ac⟩ := small left l
  obtain ⟨el, eu, df⟩ := small right r
  have sum : (d * f - b ^ 2) + (a * c - e ^ 2) = -10 := by
    nlinarith [congrArg (fun x : ℤ => x ^ 2) (show b = -(a+c) by omega),
      congrArg (fun x : ℤ => x ^ 2) (show e = -(d+f) by omega)]
  have h := mod_two p right other
  have := sq_nonneg b
  have := sq_nonneg e
  have E : d * f - b ^ 2 = -5 := by omega
  have F : a * c - e ^ 2 = -5 := by omega
  have bb := product ⟨bl, bu⟩ (ends right r).1 (ends right r).2 (by omega) E
  have ee := product ⟨el, eu⟩ (ends left l).1 (ends left l).2 (by omega) F
  rw [show b = 0 by omega] at bb
  exact absurd bb.1 (by decide)

end ConductorDescent.Interval.Small.Signs
