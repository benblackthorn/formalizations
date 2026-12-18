module

public import ConductorDescent.Further.Family.Incidences
public import ConductorDescent.Further.Family.Cancellation
import ConductorDescent.Further.Family.Orbit

/-!
# The small point of the orbit

Removing the lifted integer heights leaves letters whose orders divide
r times the retained gcd. Every unit parameter preserves the equations
since occurrences with equal initial r-th powers receive the same height.
-/

public section

namespace ConductorDescent.Further.Family

open Boundary

universe u

variable {G : Type u} {h k r L : ℕ}

private theorem remove_height {ζ a : ℂ} {g : ℕ} {x w : ℤ} (nz : ζ ≠ 0)
    (eq : a ^ r = (ζ ^ r) ^ x) (prim : IsPrimitiveRoot (ζ ^ r) L) (dv : g ∣ L)
    (congr : ((L / g : ℕ) : ℤ) ∣ x - w) : (a * ζ⁻¹ ^ w) ^ (r * g) = 1 := by
  rw [pow_mul, mul_pow, ← zpow_natCast (ζ⁻¹ ^ w) r, zpow_comm (ζ⁻¹), zpow_natCast, inv_pow,
    inv_zpow, eq, ← div_eq_mul_inv, ← zpow_sub₀ (pow_ne_zero _ nz), ← zpow_natCast, ← zpow_mul',
    prim.zpow_eq_one_iff_dvd]
  simpa only [← Int.natCast_mul, Nat.mul_div_cancel' dv] using
    (mul_dvd_mul_left (g : ℤ) congr)

variable [Group G] [Fintype G]

/-- The two sum equations and all pooled right-lag equations have their
usual form when starting at a unit solution over a finite alphabet. -/
theorem normalized {P : OrderedRows G} (sol : UnitSolution P)
    (a : IsRow k P.1) (b : IsRow k P.2) : P ∈ normalizedPairs k G := by
  refine ⟨⟨a, b, fun t ht => ?_⟩, sol.2.1, sol.2.2.1⟩
  have lag := sol.2.2.2 t ht
  rw [add_assoc _ 1, one_add_one_eq_two] at lag
  exact eq_neg_of_add_eq_zero_left lag

/-- A small alphabet and a family, before any restrictions on the primes. -/
theorem reduce [NeZero h] (hr : 1 < r) (pos : 0 < k) (size : k = r * L)
    {P : OrderedRows G} (rows : IsRow k P.1 ∧ IsRow k P.2)
    (sp : Partitions h r P) :
    ∃ g : ℕ, g ∣ L ∧ Small h g ∧ ∃ R ∈ normalizedPairs (r * g) G, InUnitFamily R P := by
  have lo : 0 < L := Nat.pos_of_ne_zero (by intro e; simp [e] at size; omega)
  have gen := root_primitive k pos.ne'
  have prim := gen.pow pos size
  obtain ⟨c, a, ca, ma, ha⟩ := labels pos.ne' rows.1 sp.1
  obtain ⟨f, b, cb, mb, hb⟩ := labels pos.ne' rows.2 sp.2.1
  let x := fun (s : Bool) => if s then b else a
  have mark : ∀ i, x i 0 = 0 := by rintro (_|_) <;> simp [x, ma, mb]
  obtain ⟨g, gd, small, w, mw, congr, ok⟩ := lift_residues lo x mark
  let U : SiteHeights G :=
    (fun y => w false (c (some y)), fun y => w true (f (some y)))
  have nz := prim.ne_zero lo.ne'
  have edge (t : G) (i) : Recorded (root k ^ r) x w (correctedList P.1 P.2 t i ^ r)
      (heightDifference U t i) := by
    cases i with
    | inl j => exact record_lag (c := c) pos.ne' rows.1 nz false ha t j
    | inr j => exact record_lag (c := f) pos.ne' rows.2 nz true hb t j
  have sol : ∀ z : ℂ, ‖z‖ = 1 → UnitSolution (rephase P U z) := by
    refine weighted_pair hr pos.ne' rows sp U ?_ ?_ ?_
    · have e := record_row (A := P.1) (r := r) (ζ := root k ^ r) (mark false) (mw false) ca ha
      exact fun i j => respects lo prim ok (e i) (e j)
    · have e := record_row (A := P.2) (r := r) (ζ := root k ^ r) (mark true) (mw true) cb hb
      exact fun i j => respects lo prim ok (e i) (e j)
    · exact fun t i j => respects lo prim ok (edge t i) (edge t j)
  have inv : ‖(root k)⁻¹‖ = 1 := by
    rw [norm_inv, Complex.norm_eq_one_of_pow_eq_one gen.pow_eq_one pos.ne', inv_one]
  refine ⟨g, gd, small, rephase P U (root k)⁻¹, normalized (sol _ inv) ?_ ?_,
    return_to_start sol inv⟩
  · exact fun i => remove_height (gen.ne_zero pos.ne') (ha (some i)) prim gd
      (congr false (c (some i)))
  · exact fun i => remove_height (gen.ne_zero pos.ne') (hb (some i)) prim gd
      (congr true (f (some i)))

end ConductorDescent.Further.Family
