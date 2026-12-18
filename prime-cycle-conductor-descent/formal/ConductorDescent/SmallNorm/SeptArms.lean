module

public import ConductorDescent.SmallNorm.SeptEdges

/-!
# Two seventh-root directions do not cover four classes

If all six edges used two directions, the four cubes would
belong to one coset of the seventh roots. Divide by the first
cube and read the other three exponents modulo seven. For
each possible pair of directions check that at least one of
the six differences lies outside them.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary Finset

variable {k m l n x y : ℕ} {H : ℕ → ℂ} {i j : Fin 3} {a b : Fin 7}

theorem primitive : IsPrimitiveRoot (root 7) 7 := root_primitive 7 (by decide)

/-- Representatives of the three inverse pairs. -/
@[expose]
noncomputable def arm (i : Fin 3) : ℂ := root 7 ^ (i.val + 1)

theorem seventh (i : Fin 3) : arm i ∈ roots 7 := letter_pow primitive.pow_eq_one

theorem arm_ne (i : Fin 3) : arm i ≠ 1 := by
  intro h
  have := primitive.dvd_of_pow_eq_one _ h
  omega

theorem arm_cube (i : Fin 3) : (arm i) ^ 3 ≠ 1 := by
  unfold arm
  rw [← pow_mul]
  intro h
  have := primitive.dvd_of_pow_eq_one _ h
  omega

theorem exponents (h : root 7 ^ x = root 7 ^ y) : x % 7 = y % 7 := by
  rw [pow_eq_pow_mod x primitive.pow_eq_one, pow_eq_pow_mod y primitive.pow_eq_one] at h
  exact primitive.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h

theorem arm_distinct (ne : i ≠ j) : (arm i) ^ 3 ≠ (arm j) ^ 3 := by
  unfold arm
  rw [← pow_mul, ← pow_mul]
  intro same
  have := exponents same
  exact ne (Fin.ext (by omega))

theorem not_inverse (i j : Fin 3) : (arm i) ^ 3 * (arm j) ^ 3 ≠ 1 := by
  unfold arm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  intro h
  have := primitive.dvd_of_pow_eq_one _ h
  omega

private theorem seventh_power {s : ℕ} {a b : ℕ}
    (h : Connects H (root 7 ^ s) a b) :
    (H a ^ 3) ^ 7 = (H b ^ 3) ^ 7 := by
  have eq : (root 7 ^ s) ^ 7 = 1 := letter_pow primitive.pow_eq_one
  rcases h with u | u
  · rw [u, mul_pow, eq, one_mul]
  rw [u, mul_pow, eq, one_mul]

private theorem potential (bs : Bases k m H)
    (eq : Connects H ((arm i) ^ 3) x 0 ∨ Connects H ((arm j) ^ 3) x 0) :
    ∃ a : Fin 7, H x ^ 3 = root 7 ^ a.val * H 0 ^ 3 := by
  have nz := pow_ne_zero 3 (bs.ne bs.pos)
  have same : (H x ^ 3) ^ 7 = (H 0 ^ 3) ^ 7 := by
    simp only [arm, ← pow_mul] at eq
    exact eq.elim seventh_power seventh_power
  have seventh : (H x ^ 3 / H 0 ^ 3) ^ 7 = 1 := by
    rw [div_pow, same, div_self (pow_ne_zero 7 nz)]
  obtain ⟨a, ha, e⟩ := primitive.eq_pow_of_pow_eq_one seventh
  exact ⟨⟨a, ha⟩, (div_eq_iff nz).mp e.symm⟩

private def near (i : Fin 3) (a b : Fin 7) : Prop :=
  a.val = ((i.val + 1) * 3 + b.val) % 7 ∨ b.val = ((i.val + 1) * 3 + a.val) % 7

private instance nearDec (i : Fin 3) (a b : Fin 7) : Decidable (near i a b) := by
  unfold near
  infer_instance

private theorem adjacent (bs : Bases k m H) (u : H x ^ 3 = root 7 ^ a.val * H 0 ^ 3)
    (v : H y ^ 3 = root 7 ^ b.val * H 0 ^ 3) (h : Connects H ((arm i) ^ 3) x y) :
    near i a b := by
  have nz := pow_ne_zero 3 (bs.ne bs.pos)
  simp only [Connects, arm, ← pow_mul, u, v, ← mul_assoc, ← pow_add] at h
  rcases h with h | h
  · exact Or.inl ((Nat.mod_eq_of_lt a.isLt).symm.trans
      (exponents (mul_right_cancel₀ nz h)))
  exact Or.inr ((Nat.mod_eq_of_lt b.isLt).symm.trans
    (exponents (mul_right_cancel₀ nz h)))

private theorem no_four : ∀ i j : Fin 3, ∀ x y z : Fin 7,
    (near i x 0 ∨ near j x 0) → (near i y 0 ∨ near j y 0) →
    (near i z 0 ∨ near j z 0) → (near i y x ∨ near j y x) →
    (near i z x ∨ near j z x) → (near i z y ∨ near j z y) → False := by
  decide +kernel

theorem missed_edge (bs : Bases k m H) (u : Route m H (arm i) l)
    (v : Route m H (arm j) n) : support l ∪ support n ≠ univ := by
  intro all
  have step (a b : ℕ) (x : a < 4) (y : b < a) :
      Connects H ((arm i) ^ 3) a b ∨ Connects H ((arm j) ^ 3) a b := by
    obtain ⟨r, ha, hb⟩ := edge_of_lt x y
    have mem : r ∈ support l ∪ support n := by rw [all]; exact mem_univ _
    rw [← ha, ← hb]
    exact (mem_union.mp mem).imp (fun t => (u.connection t).2.2)
      (fun t => (v.connection t).2.2)
  have close {a b : ℕ} {r s : Fin 7} (x : a < 4) (y : b < a)
      (h : H a ^ 3 = root 7 ^ r.val * H 0 ^ 3) (k : H b ^ 3 = root 7 ^ s.val * H 0 ^ 3) :
      near i r s ∨ near j r s :=
    (step a b x y).imp (adjacent bs h k) (adjacent bs h k)
  obtain ⟨x, hx⟩ := potential bs (step 1 0 (by decide) (by decide))
  obtain ⟨y, hy⟩ := potential bs (step 2 0 (by decide) (by decide))
  obtain ⟨z, hz⟩ := potential bs (step 3 0 (by decide) (by decide))
  have zero : H 0 ^ 3 = root 7 ^ (0 : Fin 7).val * H 0 ^ 3 := by simp
  exact no_four i j x y z (close (by decide) (by decide) hx zero)
    (close (by decide) (by decide) hy zero) (close (by decide) (by decide) hz zero)
    (close (by decide) (by decide) hy hx) (close (by decide) (by decide) hz hx)
    (close (by decide) (by decide) hz hy)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
