module

public import ConductorDescent.SmallNorm.CodeBlocks
public import ConductorDescent.SmallNorm.CosetWeights
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.Generators

/-!
# Additive tests modulo an integer

The cycle checks on the three lists of offsets give weights
on the base coset. Scaling a vanishing list tests an arbitrary
translate of that coset. Conjugation and scaling both preserve
the bound on the number of labels.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

variable {n p s k : ℕ} {w : ℕ → ℕ} {ξ : ℂ}

/-- Extend a table on exponents by zero outside the base. -/
noncomputable def residue (ξ : ℂ) (w : ℕ → ℕ) (z : ℂ) : ZMod n :=
  if z ^ 105 = 1 then w (code ξ z) else 0

theorem residue_at (h : IsPrimitiveRoot ξ 105) (w : ℕ → ℕ) {i : ℕ} (lo : i < 105) :
    residue (n := n) ξ w (ξ ^ i) = w i := by
  rw [residue, ite_eq_left (show (ξ ^ i) ^ 105 = 1 from letter_pow h.pow_eq_one),
    code_exponent h lo]

theorem residue_out (ξ : ℂ) (w : ℕ → ℕ) {z : ℂ} (out : z ^ 105 ≠ 1) :
    residue (n := n) ξ w z = 0 := ite_eq_right out

private theorem residue_cycle (h : IsPrimitiveRoot ξ 105)
    (pp : p.Prime) (step : 105 = s * p) (test : CycleTest n s p w)
    (i : ℕ) :
    ((cycleBag p (ξ ^ i)).map (residue (n := n) ξ w)).sum = 0 := by
  have pos : 0 < s := by
    by_contra! low
    rw [Nat.eq_zero_of_le_zero low, zero_mul] at step
    omega
  let j : Fin s := ⟨i % s, Nat.mod_lt i pos⟩
  have same : (ξ ^ i) ^ p = (ξ ^ j.val) ^ p := by
    rw [pow_right_comm, pow_right_comm ξ j.val]
    exact (mod_power (h.pow (by decide) (step.trans (mul_comm _ _))) i).symm
  have : NeZero p := ⟨pp.ne_zero⟩
  rw [Eight.cycle_by_power pp (pow_ne_zero _ (h.ne_zero (by decide)))
      (pow_ne_zero _ (h.ne_zero (by decide))) same,
    cycle_generator (h.pow (by decide) step), rowBag, Multiset.map_map]
  change (∑ l : Fin p, residue (n := n) ξ w (ξ ^ j.val * (ξ ^ s) ^ l.val)) = 0
  have low (l : Fin p) : j.val + s * l.val < 105 := by
    have bound := Nat.mul_le_mul_left s l.isLt
    rw [Nat.mul_succ, ← step] at bound
    omega
  simp only [← pow_mul, ← pow_add, residue_at h w (low _)]
  rw [← Nat.cast_sum, ← ZMod.natCast_mod, test j, Nat.cast_zero]

theorem residue_test (h : IsPrimitiveRoot ξ 105) (test : BaseTest n w) :
    CosetWeight (residue (n := n) ξ w) := by
  refine ⟨fun _ out => residue_out _ _ out, ?_⟩
  intro q prime dv z hz
  obtain ⟨j, _, rfl⟩ := h.eq_pow_of_pow_eq_one hz
  rw [show 105 = 3 * (5 * 7) by decide, prime.dvd_mul, prime.dvd_mul] at dv
  rcases dv with three | five | seven
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three
    exact residue_cycle h prime rfl test.1 j
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp five
    exact residue_cycle h prime rfl test.2.1 j
  obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp seven
  exact residue_cycle h prime rfl test.2.2 j

end ConductorDescent.SmallNorm.Time

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {R : Type*} [AddCommGroup R] {W : ℂ → R} {k : ℕ} {X : Multiset ℂ}

theorem CosetWeight.transform (test : CosetWeight W) (ho : Odd k)
    (few : (powerImage 105 X).card ≤ 9)
    (f g : ℂ → ℂ) (legal : ∀ z ∈ X, f z ∈ roots k) (sum : (X.map f).sum = 0)
    (lab : ∀ z, f z ^ 105 = g (z ^ 105)) : (X.map (fun z => W (f z))).sum = 0 := by
  have sub : powerImage 105 (X.map f) ⊆ (powerImage 105 X).image g := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hb
    rw [lab]
    exact mem_image.mpr ⟨_, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz), rfl⟩
  have ok : AllLetters k (X.map f) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    exact legal z hz
  have van := test.vanish ho ok sum ((card_le_card sub).trans (card_image_le.trans few))
  rwa [Multiset.map_map] at van

end ConductorDescent.SmallNorm
