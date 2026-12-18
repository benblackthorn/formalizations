module

public import ConductorDescent.Applications.DigitAffine

/-!
# Using the rows after the initial products

Rows with pivot positions past the initial triangular block
have zero coefficients on those products. Their affine parts
therefore vanish at every solution. The last coordinate of
such an affine solution is one, so it must be a free column.
-/

public section

namespace ConductorDescent.DigitCheck

variable {w p q o k e m : ℕ} {A Q : ℕ → Lanes} {y z : Word}

private theorem pivot_prefix (hp : p < w) {i : ℕ}
    (hi : triangle k + i < triangle (k + e)) (z : Word) :
    score w p (triangle k) (pivot w (triangle (k + e)) 32 Q (triangle k + i)) z = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hl := Finset.mem_range.mp hj
  rw [pivot_lower hp hi (by omega), zero_mul]

theorem TailAt.satisfies (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q)
    (hz : Products (k + e) z y) (hs : Satisfies w p (triangle (k + e)) 32 Q z)
    (hm : triangle k + m ≤ triangle (k + e)) :
    Satisfies (w * q) (o * w + p) (k + 1) m
      (affineMatrix w q k e A (pivot w (triangle (k + e)) 32 Q)) (augment k y) := by
  intro i hi
  have he : DigitCheck.score w p (triangle (k + e))
      (pivot w (triangle (k + e)) 32 Q (triangle k + i)) z = 0 :=
    (hs.clear hp _).normal hp _
  have hb : triangle k + i < triangle (k + e) := by omega
  rw [hz.split, pivot_prefix hp hb, zero_add] at he
  rw [affineMatrix, h.score hp ho]
  exact he

theorem last_augment (k : ℕ) (y : Word) : augment k y k = 1 := by
  rw [augment, ite_eq_left rfl]

theorem Satisfies.last_constant {M : ℕ → Lanes}
    (h : Satisfies w p (k + 1) m M (augment k y)) (hp : p < w) :
    coeff w p k (pivot w (k + 1) m M k) = 0 :=
  h.last_free hp (Nat.lt_succ_self k) (by rw [last_augment]; decide)
    (fun _ _ _ => by omega)

end ConductorDescent.DigitCheck
