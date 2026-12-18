module

public import ConductorDescent.Applications.SparseScore
import Mathlib.Tactic.Abel

/-!
# Testing a proposed combination of the thirty equations

Any solution has scalar product zero with every combination
of rows. If no assignment of signs makes one such combination
zero, the affine system has no solution in signs.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

open Triples
open Progression (Coeffs)
open Unequal (Test rhs)

/-- Constant term from the norms and the two mass equations. -/
@[expose]
def constant (A X Z : ℕ → ℕ) (L : ℕ → Lanes) :=
  let b := total (fun i => times (L i) (rhs A X Z (i + 1))) 28
  plus b (diff (L 28) (L 29))

/-- One row combination per system. -/
@[expose]
def row (q : ℕ) (A X Z : ℕ → ℕ) (L : ℕ → Lanes) :=
  joined (combine q A X L 28) (combine q Z A L 29) (constant A X Z L)

variable {q p n : ℕ} {A X Z : ℕ → ℕ} {u v : Coeffs}

private theorem equation (h : Test (read A p) (read X p) (read Z p) u v n) (t : ℕ) :
    (rhs A X Z (t + 1)).atBit p =
      -(Unequal.action (read Z p) (read A p) v (t + 1 : ℕ) +
        Unequal.action (read A p) (read X p) u (t + 1 : ℕ)) := by
  rw [h.law.equation, rhs, at_minus, at_plus, at_plus, at_plus,
    Twin.of_energy (fun _ hi => Twin.marked A p hi),
    Twin.of_energy (fun _ hi => Twin.marked X p hi),
    Twin.of_energy (fun _ hi => Twin.marked Z p hi)]

theorem vanishes (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    (L : ℕ → Lanes) :
    scalar p 59 (row q A X Z L) (values (read A p) (read X p) (read Z p) u v) = 0 := by
  rw [row, blocks_score hp h, constant, at_plus, at_diff, at_total]
  have hs := equation h
  simp only [at_times, hs, mul_neg, mul_add, mul_one, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  abel

theorem zero_attained (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    (L : ℕ → Lanes) : (scan q (row q A X Z L) 59 0).testBit p = true := by
  have he := attainable (s := row q A X Z L) hp
    (n := 59) (x := values (read A p) (read X p) (read Z p) u v) (fun i _ => signs h i)
  rwa [vanishes hp h, ZMod.val_zero] at he

end ConductorDescent.SparseRows
