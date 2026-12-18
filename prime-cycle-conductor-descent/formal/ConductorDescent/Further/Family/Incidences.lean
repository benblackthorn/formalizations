module

public import ConductorDescent.Further.Family.Kernel
public import ConductorDescent.Further.Family.Labels

/-!
# From products of letters to differences of exponents

A letter uses an incidence ending at slot zero. A right-lag product uses
the ordered pair of its two slots. The same argument applies to the two
inserted ones.
-/

public section

namespace ConductorDescent.Further.Family

open Boundary

universe u

variable {G : Type u} {h k r L : ℕ}

/-- A power and the height to be assigned to its occurrence. -/
@[expose] def Recorded (ζ : ℂ) (x w : Bool → Fin h → ℤ) (a : ℂ) (j : ℤ) : Prop :=
  ∃ e : Incidence h, a = ζ ^ incidenceValue x e ∧ j = incidenceValue w e

variable {ζ : ℂ} {x w : Bool → Fin h → ℤ}

/-- Equality in the alphabet lifts to equality of integer heights. -/
theorem respects (pos : 0 < L) (prim : IsPrimitiveRoot ζ L)
    (ok : ∀ e f, (L : ℤ) ∣ incidenceValue x e - incidenceValue x f →
      incidenceValue w e = incidenceValue w f) {a b : ℂ} {i j : ℤ}
    (u : Recorded ζ x w a i) (v : Recorded ζ x w b j) (eq : a = b) : i = j := by
  obtain ⟨e, rfl, rfl⟩ := u
  obtain ⟨f, rfl, rfl⟩ := v
  apply ok
  have nz := prim.ne_zero pos.ne'
  rw [← prim.zpow_eq_one_iff_dvd, zpow_sub₀ nz, eq, div_self (zpow_ne_zero _ nz)]

variable [NeZero h] {A : G → ℂ} {c : Option G → Fin h} {b : Bool}

theorem record_row (mx : x b 0 = 0) (mw : w b 0 = 0) (mark : c none = 0)
    (enc : ∀ i, completedRow A i ^ r = ζ ^ x b (c i)) (i : Option G) :
    Recorded ζ x w (completedRow A i ^ r) (i.elim 0 (fun t => w b (c (some t)))) := by
  refine ⟨(b, c i, 0), by simp [incidenceValue, mx, enc], ?_⟩
  cases i <;> simp [incidenceValue, mark, mw]

theorem record_lag [Group G] (hk : k ≠ 0) (row : IsRow k A) (nz : ζ ≠ 0)
    (b : Bool) (enc : ∀ i, completedRow A i ^ r = ζ ^ x b (c i)) (t : G) (i : Option G) :
    Recorded ζ x w
      (completedRow (fun j => A j * star (A (j * t))) i ^ r)
      (i.elim 0 (fun j => w b (c (some j)) - w b (c (some (j * t))))) := by
  cases i with
  | none =>
    refine ⟨(b, 0, 0), ?_, ?_⟩ <;> simp [incidenceValue, completedRow]
  | some y =>
    have val (z : G) : A z ^ r = ζ ^ x b (c (some z)) := enc (some z)
    refine ⟨(b, c (some y), c (some (y * t))), ?_, rfl⟩
    change (A y * star (A (y * t))) ^ r = ζ ^ (x b _ - x b _)
    rw [star_eq_inv hk (row _), mul_pow, inv_pow, val, val, zpow_sub₀ nz, div_eq_mul_inv]

end ConductorDescent.Further.Family
