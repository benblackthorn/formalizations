module

import ConductorDescent.SmallNorm.CubicShift
public import ConductorDescent.SmallNorm.TernarySeparation

/-!
# Fifth-root translates after seventh powering

Scale a vanishing list in one coset of the 105th roots into the
subgroup. Split it by fifth-root exponent and remove the fifth-root
factor in each part. The resulting lists of twenty-first roots have
equal sums, hence the same cubic differences modulo seven after
seventh powering. A fifth-root translation permutes the parts.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset ConductorDescent.Interval

variable {k : ℕ} {X : Multiset ℂ} {r : ℂ}

private theorem shift (letters : AllLetters 105 X) (zero : X.sum = 0)
    (hr : r ∈ roots 5) : SameCounts 7 X (X.map (r * ·)) := by
  refine shift_counts (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ letters zero hr
  intro p hp hd
  rw [show 105 = 3 * (7 * 5) by decide, hp.dvd_mul, hp.dvd_mul] at hd
  simpa only [Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)] using hd

private theorem parts (S : Finset ℂ) (cover : ∀ x ∈ X, x ^ 105 ∈ S) :
    ∑ z ∈ S, X.filter (fun x => x ^ 105 = z) = X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | @cons a Y ih =>
    have mem := cover a (Multiset.mem_cons_self _ _)
    have identity (z : ℂ) :
        (a ::ₘ Y).filter (fun x => x ^ 105 = z) =
          (if a ^ 105 = z then ({a} : Multiset ℂ) else 0) +
            Y.filter (fun x => x ^ 105 = z) := by
      by_cases eq : a ^ 105 = z <;> simp [eq]
    simp only [identity, sum_add_distrib, ih (fun x hx => cover x (Multiset.mem_cons_of_mem hx))]
    simp [mem]

private theorem part (hk : 0 < k) (legal : AllLetters k X) (zero : X.sum = 0)
    {z : ℂ} (same : ∀ x ∈ X, x ^ 105 = z) (hr : r ∈ roots 5) :
    SameCounts 7 X (X.map (r * ·)) := by
  by_cases nil : X = 0
  · simp [nil, SameCounts, powerCount]
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp
    (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp nil))
  have nz := letter_ne_zero hk.ne' (legal _ ha)
  let Y := X.map (a⁻¹ * ·)
  have bound : AllLetters 105 Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    change (a⁻¹ * x) ^ 105 = 1
    rw [mul_pow, inv_pow, same x hx, ← same a ha, inv_mul_cancel₀ (pow_ne_zero _ nz)]
  have van : Y.sum = 0 := by
    rw [show Y = X.map (a⁻¹ * ·) from rfl, Multiset.sum_map_mul_left,
      Multiset.map_id', zero, mul_zero]
  have h := (shift bound van hr).scale nz
  simpa only [Y, Multiset.map_map, Function.comp_def, mul_left_comm a r,
    mul_inv_cancel_left₀ nz, Multiset.map_id'] using h

theorem translated (hk : 0 < k) (legal : AllLetters k X)
    (zero : ∀ z : ℂ, (X.filter (fun x => x ^ 105 = z)).sum = 0)
    (hr : r ∈ roots 5) : SameCounts 7 X (X.map (r * ·)) := by
  let f := fun z : ℂ => X.filter (fun x => x ^ 105 = z)
  have step (z : ℂ) : SameCounts 7 (f z) ((f z).map (r * ·)) :=
    part hk (fun x hx => legal _ (Multiset.mem_filter.mp hx).1) (zero z)
      (fun x hx => (Multiset.mem_filter.mp hx).2) hr
  let S := powerImage 105 X
  have cover : ∀ x ∈ X, x ^ 105 ∈ S :=
    fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)
  let F : Multiset ℂ →+ Multiset ℂ :=
    ⟨⟨fun V => V.map (r * ·), rfl⟩, fun _ _ => Multiset.map_add ..⟩
  have h : SameCounts 7 (∑ z ∈ S, f z) (∑ z ∈ S, F (f z)) := SameCounts.sum step S
  rw [← map_sum, show ∑ z ∈ S, f z = X from parts S cover] at h
  exact h

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
