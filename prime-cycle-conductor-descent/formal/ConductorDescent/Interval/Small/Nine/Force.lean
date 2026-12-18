module

public import ConductorDescent.Interval.Small.Nine.Filter
public import ConductorDescent.Interval.Small.Nine.Join

/-!
# Why the finite tests force both pentagons
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

variable {x y : Drawing m}

theorem scanned (all : Scanned 0 887) {n : ℕ} (h : n < 887) : checkWord n = true := by
  have a := all.checked
  unfold testBlock at a
  have hit : n ∈ List.range' 0 887 := by
    rw [← List.range_eq_range']
    exact List.mem_range.mpr h
  exact List.all_eq_true.mp a n hit

theorem Drawing.forced (all : Scanned 0 887)
    (q : x.coarse = -y.coarse) (u : x.fine = -y.fine) :
    x.n = 16 ∧ y.n = 16 := by
  have e : (x.firstSum : ℤ) - ((30 * 1073741824 : ℕ) : ℤ) =
      -((y.firstSum : ℤ) - ((30 * 1073741824 : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, x.offset, y.offset, q]
  obtain ⟨left, right⟩ := matched e (x.test (scanned all x.numbered))
    (y.test (scanned all y.numbered))
  have e' : ((x.firstSum : ℤ) - 30 * 1073741824 + x.fine) * (m+1) =
      -(((y.firstSum : ℤ) - 30 * 1073741824 + y.fine) * (m+1)) := by
    rw [x.offset, y.offset, q, u]
    ring
  unfold Drawing.fine at e'
  rw [← second_read, ← second_read] at e'
  have a := List.all_eq_true.mp left _ x.panelled
  have b := List.all_eq_true.mp right _ y.panelled
  simp only [liftTest, panel] at a b
  simp only [panel] at e'
  simpa only [beq_iff_eq] using matched e' a b

end ConductorDescent.Interval.Small.NineSites
