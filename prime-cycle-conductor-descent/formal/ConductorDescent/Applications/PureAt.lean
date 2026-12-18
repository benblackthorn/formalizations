module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Applications.SplitPairs
import ConductorDescent.Applications.CoprimePowers

/-!
# Removing a factor of two

If the test at ten holds, raising to the q-th power shows that
a split pair over order 10q is already a pair over order 5q,
whenever q is prime to five.
-/

public section

namespace ConductorDescent

/-- Test purity at one prescribed multiple of the fifth-root alphabet. -/
@[expose]
def PureAt (m : ℕ) : Prop :=
  ∀ A B : CyclicTime 24 → ℂ, SplitPair 5 A B →
    IsRow (5 * m) A → IsRow (5 * m) B → IsRow 5 A ∧ IsRow 5 B

theorem SplitPair.remove_sign {A B : CyclicTime 24 → ℂ} (h : PureAt 2)
    {q : ℕ} (hq : q.Coprime 5) (hp : SplitPair 5 A B)
    (ha : IsRow (10 * q) A) (hb : IsRow (10 * q) B) :
    IsRow (5 * q) A ∧ IsRow (5 * q) B := by
  have rise {W : CyclicTime 24 → ℂ} (hw : IsRow (10 * q) W) :
      IsRow 10 (fun x => W x ^ q) := by
    intro x
    change (W x ^ q) ^ 10 = 1
    rw [pow_right_comm, ← pow_mul]
    exact hw x
  have fall {W : CyclicTime 24 → ℂ} (hw : IsRow 5 (fun x => W x ^ q)) :
      IsRow (5 * q) W := by
    intro x
    change W x ^ (5 * q) = 1
    rw [pow_mul, pow_right_comm]
    exact hw x
  obtain ⟨hu, hv⟩ := h _ _ (hp.power hq) (rise ha) (rise hb)
  exact ⟨fall hu, fall hv⟩

end ConductorDescent
