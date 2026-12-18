module

public import ConductorDescent.SmallNorm.TernarySymbols
import ConductorDescent.Interval.TriangleLists

/-!
# Blocks in the symbol alphabet

A cycle of length q is unchanged when its phase is multiplied
by a qth root of unity. Within a fixed coset a triangle needs
only the fifth-root exponent and a pentagon the cubic exponent.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval Finset

variable {H : ℕ → ℂ} {L M : List ℕ} {X Y : Multiset ℂ} {x i a b : ℕ}

/-- Three symbols with the given coset and fifth-root label and all cubic exponents. -/
@[expose]
def triangle (i : ℕ) : List ℕ := [3 * i, 3 * i + 1, 3 * i + 2]

/-- Five symbols with the given coset and cubic exponent and all fifth-root labels. -/
@[expose]
def five (i : ℕ) : List ℕ :=
  let x := 15 * (i / 3) + i % 3
  [x, x + 3, x + 6, x + 9, x + 12]

/-- A list of symbols using only first representatives. -/
structure Fits (H : ℕ → ℂ) (L : List ℕ) (X : Multiset ℂ) : Prop where
  valid : ∀ x ∈ L, first H (x / 15) = x / 15
  eq : (L : Multiset ℕ).map (symbol (root 5) (root 3) H) = X

theorem Fits.append (p : Fits H L X) (q : Fits H M Y) : Fits H (L ++ M) (X + Y) := by
  refine ⟨fun x mem => ?_, by rw [← Multiset.coe_add, Multiset.map_add, p.eq, q.eq]⟩
  exact (List.mem_append.mp mem).elim (p.valid _) (q.valid _)

theorem Fits.repeat (n : ℕ) (v : first H (x / 15) = x / 15) :
    Fits H (List.replicate n x)
      (Multiset.replicate n (symbol (root 5) (root 3) H x)) := by
  constructor
  · intro y hy
    exact (List.mem_replicate.mp hy).2.symm ▸ v
  · rw [Multiset.coe_replicate, Multiset.map_replicate]

theorem Fits.ones (base : H 0 = 1) (n : ℕ) :
    Fits H (List.replicate n 0) (Multiset.replicate n 1) := by
  simpa [symbol, base] using Fits.repeat (H := H) (x := 0) n (first_zero H)

theorem Fits.cons (base : H 0 = 1) (p : Fits H L X) : Fits H (0 :: L) (1 ::ₘ X) := by
  simpa using (Fits.ones base 1).append p

private theorem cycle_same {q : ℕ} {x y : ℂ} (hp : q.Prime) (ny : y ≠ 0)
    (h : x ^ q = y ^ q) : cycleBag q x = cycleBag q y := by
  have nx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at h
    exact pow_ne_zero _ ny h.symm
  apply Multiset.ext.mpr
  intro z
  rw [Triangles.cycle_multiplicity hp nx, Triangles.cycle_multiplicity hp ny, h]

private theorem small_position (H : ℕ → ℂ) (i m a : ℕ) (lt : a < m)
    (zero : first H i = i → a = 0) : m * first H i + a < m * i + 1 := by
  rcases (first_le H i).eq_or_lt with eq | le
  · rw [zero eq, eq]
    omega
  have := Nat.mul_le_mul_left m le
  rw [Nat.mul_succ] at this
  omega

theorem point_position (nz : ∀ j, H j ≠ 0) (i : ℕ) :
    ∃ x : Fin (15 * i + 1),
      Fits H (List.replicate 7 x.val) (Multiset.replicate 7 (H i)) := by
  obtain ⟨a, b, ha, hb, zero, eq⟩ := phase_position nz i
  let x := 15 * first H i + 3 * a + b
  have small : x < 15 * i + 1 := by
    rw [show x = 15 * first H i + (3 * a + b) by unfold x; omega]
    exact small_position H i _ _ (by omega) (fun h => by rw [(zero h).1, (zero h).2])
  have v : first H (x / 15) = x / 15 := by
    rw [show x / 15 = first H i by unfold x; omega, first_first]
  refine ⟨⟨x, small⟩, ?_⟩
  have f := Fits.repeat 7 v
  unfold x at f
  rw [symbol_at _ _ _ _ _ _ ha hb, eq] at f
  exact f

private theorem triangle_entry (H : ℕ → ℂ) (i a : ℕ) (ha : a < 5)
    (j : ℕ) (hj : j < 3) :
    symbol (root 5) (root 3) H (3 * (5 * i + a) + j) =
      H i * root 5 ^ a * root 3 ^ j := by
  rw [show 3 * (5 * i + a) + j = 15 * i + 3 * a + j by omega,
    symbol_at _ _ _ _ _ _ ha hj]

private theorem triangle_fits (H : ℕ → ℂ) (hi : first H i = i) (ha : a < 5) :
    Fits H (triangle (5 * i + a)) (cycleBag 3 (H i * root 5 ^ a)) := by
  constructor
  · intro x mem
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [show x / 15 = i by omega, hi]
  rw [cycleBag, rowBag, show (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} by decide]
  have val := triangle_entry H i a ha
  have v0 := val 0 (by decide)
  rw [Nat.add_zero] at v0
  simp only [triangle, ← Multiset.cons_coe, Multiset.map_cons,
    Multiset.map_singleton, v0, val 1 (by decide), val 2 (by decide)]
  rfl

theorem triangle_position (nz : ∀ j, H j ≠ 0) (i : ℕ) :
    ∃ x : Fin (5 * i + 1), Fits H (triangle x.val) (cycleBag 3 (H i)) := by
  obtain ⟨a, b, ha, hb, zero, eq⟩ := phase_position nz i
  have same : (H (first H i) * root 5 ^ a) ^ 3 = H i ^ 3 := by
    have h := congrArg (· ^ 3) eq
    rw [mul_pow, letter_pow (j := b) (root_primitive 3 (by decide)).pow_eq_one, mul_one] at h
    exact h
  refine ⟨⟨_, small_position H i 5 _ ha (fun h => (zero h).1)⟩, ?_⟩
  rw [← cycle_same (by decide) (nz _) same]
  exact triangle_fits H (first_first H i) ha

private theorem five_entry (H : ℕ → ℂ) (i b : ℕ) (hb : b < 3)
    (j : ℕ) (hj : j < 5) :
    symbol (root 5) (root 3) H (15 * i + b + 3 * j) =
      H i * root 3 ^ b * root 5 ^ j := by
  rw [show 15 * i + b + 3 * j = 15 * i + 3 * j + b by omega,
    symbol_at _ _ _ _ _ _ hj hb, mul_right_comm]

private theorem five_fits (H : ℕ → ℂ) (hi : first H i = i) (hb : b < 3) :
    Fits H (five (3 * i + b)) (cycleBag 5 (H i * root 3 ^ b)) := by
  unfold five
  rw [show (3 * i + b) / 3 = i by omega, show (3 * i + b) % 3 = b by omega]
  constructor
  · intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [show x / 15 = i by omega, hi]
  rw [cycleBag, rowBag, show (univ : Finset (Fin 5)).val =
    0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4} by decide]
  have val := five_entry H i b hb
  have v0 := val 0 (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at v0
  simp only [← Multiset.cons_coe, Multiset.map_cons,
    Multiset.map_singleton, v0]
  have v1 := val 1 (by decide)
  have v2 := val 2 (by decide)
  have v3 := val 3 (by decide)
  have v4 := val 4 (by decide)
  simp only [Nat.reduceMul] at v1 v2 v3 v4
  rw [v1, v2, v3, v4]
  rfl

theorem five_position (nz : ∀ j, H j ≠ 0) (i : ℕ) :
    ∃ x : Fin (3 * i + 1), Fits H (five x.val) (cycleBag 5 (H i)) := by
  obtain ⟨a, b, ha, hb, zero, eq⟩ := phase_position nz i
  have same : (H (first H i) * root 3 ^ b) ^ 5 = H i ^ 5 := by
    rw [mul_right_comm] at eq
    have h := congrArg (· ^ 5) eq
    rw [mul_pow, letter_pow (j := a) (root_primitive 5 (by decide)).pow_eq_one, mul_one] at h
    exact h
  refine ⟨⟨_, small_position H i 3 _ hb (fun h => (zero h).2)⟩, ?_⟩
  rw [← cycle_same (by decide) (nz _) same]
  exact five_fits H (first_first H i) hb

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
