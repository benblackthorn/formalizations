module

public import ConductorDescent.Interval.Small.Nine.Reader

/-!
# Adding selectors and accounting for the common offset
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- The coefficient of the selector p is s after removing one offset
for each unit of multiplicity. Keep the two size bounds until the last step. -/
@[expose]
def Charge (f : ℕ → ℕ) (p : ℕ) (s : ℤ) (m : ℕ) : Prop :=
  ∃ z, Window (matrix f * p) z (m * (9 * (9 * 2^31))) ∧
    (z : ℤ) = s + (m : ℤ) * 1073741824

namespace Charge

variable {f : ℕ → ℕ} {i j : ℕ} {s t : ℤ}

theorem one (f : ℕ → ℕ) (hi : i < 9) (hj : j < 9) :
    Charge f (edge i j) (entry probeWeight (f i) (f j)) 1 := by
  refine ⟨amount (f i) (f j), ?_, ?_⟩
  · rw [one_mul]
    exact Window.entry f hi hj
  simpa only [Nat.cast_one, one_mul] using amount_eq (f i) (f j)

theorem add (a : Charge f p s i) (b : Charge f q t j) :
    Charge f (p + q) (s + t) (i + j) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  refine ⟨x+y, ?_, ?_⟩
  · rw [mul_add, add_mul]
    exact hx.add hy
  rw [Nat.cast_add, ex, ey, Nat.cast_add]
  ring

theorem scale (c : ℕ) (a : Charge f p s i) :
    Charge f (c * p) (c * s) (c * i) := by
  obtain ⟨x,hx,ex⟩ := a
  refine ⟨c*x, ?_, ?_⟩
  · rw [mul_left_comm, mul_assoc c]
    exact hx.scale c
  rw [Nat.cast_mul, ex, Nat.cast_mul]
  ring

theorem sum {n : ℕ} (a : Fin n → ℕ) (v : Fin n → ℤ) (m : ℕ)
    (h : ∀ i, Charge f (a i) (v i) m) :
    Charge f (∑ i, a i) (∑ i, v i) (n*m) := by
  unfold Charge at h
  choose x hx ex using h
  refine ⟨∑ i, x i, ?_, ?_⟩
  · rw [mul_sum, Nat.mul_assoc]
    exact Window.uniform _ _ _ hx
  rw [Nat.cast_sum]
  simp only [ex, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, mul_assoc]

theorem read (a : Charge f p s i) (size : i ≤ 10107) :
    (dot (matrix f) p : ℤ) = s + i * 1073741824 := by
  obtain ⟨x,hx,ex⟩ := a
  rw [hx.read ((Nat.mul_le_mul_right _ size).trans_lt (by decide)), ex]

end Charge

end ConductorDescent.Interval.Small.NineSites
