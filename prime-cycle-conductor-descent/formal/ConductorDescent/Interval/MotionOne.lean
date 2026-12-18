module

public import ConductorDescent.Interval.MotionPattern

/-!
# One parameter for the integral comparison vectors

Take a reduced direction with an entry of magnitude one. Adding three
times any direction vanishing at this entry would give another reduced
direction. Two such vectors differ by at most two at each coordinate,
so the added vector vanishes.
-/

public section

namespace ConductorDescent.Interval.Motion

universe u v

open Boundary Finset Labels
open scoped Classical

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {S T : Slots p (Fin 3) G}
  {x : Place → Label k} {z v : Place → ℤ} {j : Place}

private theorem reduced (u : z j = 1 ∨ z j = -1) : Reduced z := by
  intro d dv
  have h := dv j
  have e := Int.natAbs_dvd_natAbs.mpr h
  rcases u with eq | eq <;> simpa [eq] using e

theorem direction (v : Place → ℤ) (ok : Fits x v) (nonzero : v j ≠ 0)
    (s : Starting S T x) (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G) :
    ∃ z : Place → ℤ, Fits x z ∧ ∃ i, z i = 1 := by
  obtain ⟨w, good, primitive, _⟩ := reduce ok nonzero
  obtain ⟨i, val⟩ := step (s.pattern pp lo n ft good primitive)
  rcases val with pos | neg
  · exact ⟨w, good, i, pos⟩
  exact ⟨(-1 : ℤ) • w, good.scale _, i, by simp [neg]⟩

private theorem forced (s : Starting S T x) (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (ok : Fits x z) (one : z j = 1) (good : Fits x v) (zero : v j = 0) (i : Place) :
    v i = 0 := by
  have free := ok.add (good.scale 3)
  have eq : (z + (3 : ℤ) • v) j = 1 := by simp [one, zero]
  have low := short (s.success pp lo n ft ok (reduced (.inl one))) i
  have high := short (s.success pp lo n ft free (reduced (.inl eq))) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at high
  omega

theorem proportional (s : Starting S T x) (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (ok : Fits x z) (one : z j = 1) (i : Place) (good : Fits x v) :
    v i = z i * v j := by
  have zero : (v + (-v j) • z) j = 0 := by simp [one]
  have eq := forced s pp lo n ft ok one (good.add (ok.scale (-v j))) zero i
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg,
    sub_eq_zero, mul_comm (v j)] using eq

theorem successful (s : Starting S T x) (pp : p.Prime) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (ok : Fits x z) (one : z j = 1) :
    ((S.letter, T.letter), heights S T z) ∈ successfulAssignments p G :=
  s.success pp lo n ft ok (reduced (.inl one))

end ConductorDescent.Interval.Motion
