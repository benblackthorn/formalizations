module

public import ConductorDescent.SmallNorm.PentadBounds
public import ConductorDescent.SmallNorm.PositiveKernel

/-!
# Integer character tests on two pentads

The two parameters are a unit power of the alphabet and an additive
character of a five-cycle. Include the identity character as it
depends only on the partition into two sides.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary ConductorDescent.SmallNorm.Positive

universe u

variable {G : Type u} [Group G] [Fintype G] {g : G} {X Y : Fin 5 → G}
  {k : ℕ} {A B : G → ℂ} {ξ : ℂ}

/-- Exponents in a single orbit after applying the unit and the character. -/
@[expose]
def twist (a b : ℕ) (U : Fin 5 → ℕ) (i : Fin 5) : Fin 105 :=
  ⟨(a * U i + 21 * b * i.val) % 105, Nat.mod_lt _ (by decide)⟩

/-- A failed bound on one row. -/
@[expose]
def tooLarge (U V : Fin 5 → ℕ) (a b : ℕ) : Prop :=
  a.Coprime 105 ∧ (if b = 0 then 12 else 22) * kernel 0 <
    energy (twist a b U) + energy (twist a b V)

instance (U V : Fin 5 → ℕ) (a b : ℕ) : Decidable (tooLarge U V a b) := by
  unfold tooLarge
  infer_instance

omit [Group G] [Fintype G] in
private theorem read_twist (root : IsPrimitiveRoot ξ 105) {U : Fin 5 → ℕ}
    (read : ∀ i, A (X i) = ξ ^ U i) {u : Fin 105} {a t : ℕ}
    (congr : t ≡ u.val * a [MOD 105]) (b : ℕ) :
    ‖value ξ u (twist a b U)‖ ^ 2 =
      amplitude ((ξ ^ u.val) ^ (21 * b)) ((fun x => A x ^ t) ∘ X) := by
  suffices value ξ u (twist a b U) =
      ∑ i, A (X i) ^ t * ((ξ ^ u.val) ^ (21 * b)) ^ i.val by rw [this]; rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [character, twist]
  have power : (ξ ^ u.val) ^ 105 = 1 := by rw [pow_right_comm, root.pow_eq_one, one_pow]
  rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) power, pow_add, pow_mul, pow_mul, read,
    pow_right_comm ξ (U i), pow_eq_pow_of_modEq congr root.pow_eq_one, pow_mul ξ u.val a]

theorem Pentads.test {U V : Fin 5 → ℕ} (layout : Pentads g X Y)
    (hk : 0 < k) (size : Fintype.card G = 10) (pair : (A, B) ∈ legendrePairs k G)
    (root : IsPrimitiveRoot ξ 105)
    (read : ∀ i, A (X i) = ξ ^ U i) (other : ∀ i, A (Y i) = ξ ^ V i) (a b : ℕ) :
    ¬ tooLarge U V a b := by
  rintro ⟨cop, lt⟩
  refine lt.not_ge ?_
  let m : ℕ := if b = 0 then 12 else 22
  have cast : (if b = 0 then 12 else 22 : ℤ) = m := by unfold m; split <;> norm_num
  rw [cast]
  apply integral_bound root
  intro u good
  obtain ⟨t, unit, congr⟩ := lift_unit hk (by decide) (good.mul_left cop)
  let z := (ξ ^ u.val) ^ (21 * b)
  have hz : z ^ 5 = 1 := by
    unfold z
    rw [← pow_mul, show 21 * b * 5 = 105 * b by ring, pow_mul,
      pow_right_comm ξ, root.pow_eq_one, one_pow, one_pow]
  rw [read_twist root read congr, read_twist root other congr]
  refine (layout.bound hk size (power_pair hk pair unit) hz).trans ?_
  unfold m
  by_cases zero : b = 0
  · simp [zero, z]
  rw [ite_eq_right zero]
  split <;> norm_num

theorem tooLarge.reorder {U V : Fin 5 → ℕ} {a : ℕ} (h : tooLarge U V a 0)
    {p q : Fin 24} (bp : Function.Bijective (order p)) (bq : Function.Bijective (order q)) :
    tooLarge (U ∘ order p) (V ∘ order q) a 0 := by
  have eq (W : Fin 5 → ℕ) (f : Fin 5 → Fin 5) (bij : Function.Bijective f) :
      energy (twist a 0 (W ∘ f)) = energy (twist a 0 W) := by
    let e := Equiv.ofBijective f bij
    rw [energy, energy, ← Equiv.sum_comp e (fun i =>
      ∑ j, kernel (twist a 0 W i - twist a 0 W j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e (fun j => kernel (twist a 0 W (e i) - twist a 0 W j))]
    simp [twist, e]
  exact ⟨h.1, by rw [eq _ _ bp, eq _ _ bq]; exact h.2⟩

end ConductorDescent.SmallNorm.Time.Ten
