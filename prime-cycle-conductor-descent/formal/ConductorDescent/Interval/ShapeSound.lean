module

public import ConductorDescent.Interval.ShapeTests

/-!
# Interpreting the finite tests in the original label group

The order of the generator makes the modular comparisons exact.
Each positive test therefore gives the corresponding forbidden
configuration on the actual rows.
-/

public section

namespace ConductorDescent.Interval.Shape

universe u v

open Boundary Finset Labels Motion ConductorDescent.Interval.Basis
open scoped Classical

variable {k q : ℕ} {x : Label k} {a b : Fin 3 → ℤ} {A B : Fin 3 → Label k}
  (ord : addOrderOf x = q) (l : Represents x a A) (r : Represents x b B)
  (rules : Rules q A B)

include ord l in
private theorem nonzero {i j : Fin 3} (nz : (a i - a j) % q ≠ 0) :
    A i - A j ≠ 0 := by
  rw [l i, l j, ← sub_smul]
  intro zero
  apply nz
  simpa using (residue ord (a i - a j) 0).mp (zero.trans (zero_smul _ _).symm)

include ord l r rules

theorem reject_single (i j : Fin 3) : ¬ single q a b i j := by
  intro test
  simp only [single, Bool.and_eq_true, bne_iff_ne] at test
  obtain ⟨⟨nz, one⟩, none⟩ := test
  apply rules.single (some i) (some j)
  refine ⟨nonzero ord l nz, fun u v eq => ?_, fun u v eq => ?_⟩
  · rw [l.at_gap (some i) (some j)] at eq
    simpa using l.check ord one u v eq
  rw [l.at_gap (some i) (some j)] at eq
  exact Bool.false_ne_true (r.check ord none u v eq)

theorem reject_chain (lo : q ≤ 17) (i j t : Fin 3) : ¬ chain q a b i j t := by
  intro test
  simp only [chain, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at test
  obtain ⟨⟨⟨nz, same⟩, two⟩, none⟩ := test
  apply rules.chain lo i j t
  refine ⟨nonzero ord l nz, ?_, fun u v eq => ?_, fun u v eq => ?_⟩
  · rw [l i, l j, l t, ← sub_smul, ← sub_smul, residue ord]
    exact same
  · rw [l i, l j, ← sub_smul] at eq
    simpa using l.check ord two u v eq
  rw [l i, l j, ← sub_smul] at eq
  exact Bool.false_ne_true (r.check ord none u v eq)

theorem reject_double (lo : q = 11) (i j u v : Fin 3) : ¬ double q a b i j u v := by
  intro test
  simp only [double, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at test
  obtain ⟨⟨⟨nz, same⟩, one⟩, other⟩ := test
  apply rules.double lo i j u v
  refine ⟨nonzero ord l nz, ?_, fun s t eq => ?_, fun s t eq => ?_⟩
  · rw [l i, l j, r u, r v, ← sub_smul, ← sub_smul, residue ord]
    exact same
  · rw [l i, l j, ← sub_smul] at eq
    simpa using l.check ord one s t eq
  rw [l i, l j, ← sub_smul] at eq
  simpa using r.check ord other s t eq

end ConductorDescent.Interval.Shape
