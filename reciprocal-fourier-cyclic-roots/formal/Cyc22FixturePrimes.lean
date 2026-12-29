module

public import Mathlib.Data.Nat.Prime.Defs

public section

/- Standalone solution input, not an instance or an imported rank premise. -/
namespace Cyc22.Eleven.Fixture

private abbrev tile (p : ℕ) (b : Fin 15) : Prop :=
  ∀ i : Fin 20, ¬ (2 + 20 * b.val + i.val ∣ p)

private theorem cover15 (P : Fin 15 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14) : ∀ b, P b := by
  have labels : ∀ b : Fin 15,
      b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
      b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 := by decide
  intro b
  rcases labels b with e0|e1|e2|e3|e4|e5|e6|e7|e8|e9|e10|e11|e12|e13|e14 <;> subst b <;> assumption

/-- All possible small divisors are 2 through 301, with both endpoints.
For a larger proper divisor the cofactor lies in the same interval. -/
private theorem from_tiles {p : ℕ} (lo : 2 ≤ p) (hi : p < 302 * 302)
    (tests : ∀ b : Fin 15, tile p b) : Nat.Prime p := by
  have small : ∀ d : ℕ, 2 ≤ d → d < 302 → ¬ d ∣ p := by
    intro d hd hu
    let b : Fin 15 := ⟨(d - 2) / 20, by omega⟩
    let i : Fin 20 := ⟨(d - 2) % 20, by omega⟩
    have index : 2 + 20 * b.val + i.val = d := by
      change 2 + 20 * ((d - 2) / 20) + (d - 2) % 20 = d
      omega
    have check := tests b i
    rw [index] at check
    exact check
  refine Nat.prime_def_lt'.mpr ⟨lo, ?_⟩
  intro m hm mp divides
  by_cases ms : m < 302
  · exact small m hm ms divides
  obtain ⟨t, ht⟩ := divides
  have ht2 : 2 ≤ t := by
    by_contra hn
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with h | h
    · rw [h, Nat.mul_zero] at ht
      omega
    · rw [h, Nat.mul_one] at ht
      omega
  have ts : t < 302 := by
    by_contra hn
    have prod : 302 * 302 ≤ m * t := Nat.mul_le_mul (by omega) (by omega)
    rw [← ht] at prod
    exact (Nat.not_lt_of_ge prod) hi
  exact small t ht2 ts ⟨m, ht.trans (Nat.mul_comm m t)⟩

theorem prime90971 : Nat.Prime 90971 :=
  from_tiles (p := 90971) (by decide) (by decide)
    (cover15 (tile 90971)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

theorem prime91081 : Nat.Prime 91081 :=
  from_tiles (p := 91081) (by decide) (by decide)
    (cover15 (tile 91081)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide))

end Cyc22.Eleven.Fixture
