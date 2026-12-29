module

public import BHKarlssonStatement


public section

noncomputable section

namespace BHKarlsson

open scoped ComplexConjugate Matrix

/-- One block of the order-six matrix. -/
abbrev Small := Matrix (Fin 2) (Fin 2) ℂ

/-- Unit circle in multiplicative form. -/
@[expose] def Phase (z : ℂ) := z * conj z = 1

/-- The row norm condition on the central parameters. -/
@[expose] def Balanced (a b : ℂ) := a * conj a + b * conj b = 2

/-- The projective equation for flatness of an interior block. -/
@[expose] def Compatible (a b x y : ℂ) :=
  y ^ 2 * (conj b ^ 2 - conj a ^ 2 * x ^ 2) = a ^ 2 - b ^ 2 * x ^ 2

/-- Central matrix whose second row is determined by its first. -/
@[expose] def core (a b : ℂ) : Small :=
  Matrix.of ![![a,b],![conj b,-conj a]]

/-- The top edge block with a horizontal phase. -/
@[expose] def top (x : ℂ) : Small := Matrix.of ![![1,1],![x,-x]]

/-- The left edge block with a vertical phase. -/
@[expose] def side (y : ℂ) : Small := Matrix.of ![![1,y],![1,-y]]

/-- The inner block with both edge phases. -/
@[expose] def cell (A : Small) (x y : ℂ) : Small :=
  (1 / 2 : ℂ) • (side y * A * top x)

theorem Phase.ne {z : ℂ} (h : Phase z) : z ≠ 0 := by
  rintro rfl
  simp [Phase] at h

theorem Phase.neg {z : ℂ} (h : Phase z) : Phase (-z) := by
  simpa [Phase] using h

private theorem entry_phase {a b x y : ℂ} (bal : Balanced a b) (hx : Phase x)
    (hy : Phase y) (eq : Compatible a b x y) :
    Phase ((a + x*b + y*(conj b - x*conj a)) / 2) := by
  have nx : x * conj x = 1 := hx
  have ny : y * conj y = 1 := hy
  let p := a + x*b
  let q := conj b - x*conj a
  have length : p * conj p + q * conj q = 4 := by
    simp only [p, q, map_add, map_sub, map_mul, starRingEnd_self_apply]
    unfold Balanced at bal
    linear_combination (a*conj a + b*conj b) * nx + 2*bal
  have cross : p * conj y * conj q + y * q * conj p = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hx.ne hy.ne) (a := x*y)
    rw [mul_zero]
    calc
      x*y * (p * conj y * conj q + y * q * conj p) =
          x*p*conj q + y^2*(x*q*conj p) := by
        linear_combination x*p*conj q * ny
      _ = (b^2*x^2 - a^2) + y^2 * (conj b^2 - conj a^2*x^2) := by
        simp only [p, q, map_add, map_sub, map_mul, starRingEnd_self_apply]
        linear_combination (y^2*conj b*q - a*p) * nx
      _ = 0 := by rw [eq]; ring
  change Phase ((p + y*q) / 2)
  unfold Phase
  simp only [map_div₀, map_ofNat, map_add, map_mul]
  linear_combination (length + cross + q*conj q * ny) / 4

private def signed (x : ℂ) (i : Fin 2) := if i = 0 then x else -x

private theorem cell_entry (a b x y : ℂ) (i j : Fin 2) :
    cell (core a b) x y i j =
      (a + signed x j * b + signed y i * (conj b - signed x j * conj a)) / 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [cell, side, top, core, signed] <;> ring

theorem cell_flat {a b x y : ℂ} (bal : Balanced a b) (hx : Phase x)
    (hy : Phase y) (eq : Compatible a b x y) (i j : Fin 2) :
    Phase (cell (core a b) x y i j) := by
  have signs {z : ℂ} (h : Phase z) (k : Fin 2) : Phase (signed z k) := by
    unfold signed
    split
    · exact h
    · exact h.neg
  have sq (z : ℂ) (k : Fin 2) : signed z k ^ 2 = z ^ 2 := by
    unfold signed
    split <;> simp
  rw [cell_entry]
  apply entry_phase bal (signs hx j) (signs hy i)
  simpa only [Compatible, sq] using eq

end BHKarlsson
end
