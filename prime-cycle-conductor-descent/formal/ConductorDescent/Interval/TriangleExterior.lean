module

public import ConductorDescent.Interval.TriangleInterior

/-!
# External differences of the twelve layouts

One directed crossing between distinct phase classes always has a
nonzero statistic. Two such statistics, from either row, cannot
cancel. The same two checks work for all products in one nontrivial
class modulo cube roots if both rows have ninth-root phases.
-/

public section

namespace ConductorDescent.Interval.Triangles

/-- The residues used in the external test. -/
@[expose]
def externalBits : ℕ :=
    0x010020110602184002a00d14001103000859130000401a0c50022210002a +
    0x153c000110000004008821101801100028240628411620045000b81002a0 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000000a900400a2 * 2 ^ 480

/-- The residue is permitted and its additive opposite is excluded. -/
@[expose]
def separates (n : ℕ) : Prop :=
  externalBits.testBit (n % 521) = true ∧
  externalBits.testBit ((521 - n % 521) % 521) = false

/-- One directed crossing, in any of its three possible rotations. -/
theorem crossing_test : ∀ i ∈ candidates, ∀ a b : Fin 3, a ≠ b →
    ∀ d : Fin 3, separates (crossing (distinct i) a b d) := by
  unfold separates
  decide +kernel

/-- Ninth-root phases representing three distinct classes modulo cube roots. -/
theorem ninth_test : ∀ i ∈ candidates, ∀ a b : Fin 9,
    a.val % 3 ≠ 0 → b.val % 3 ≠ 0 → a.val % 3 ≠ b.val % 3 →
    separates (ninth (distinct i) a b) := by
  unfold separates
  decide +kernel

theorem separates.not_dvd {n : ℕ} (h : separates n) : ¬ 521 ∣ n := by
  intro dvd
  rw [separates, Nat.mod_eq_zero_of_dvd dvd] at h
  exact Bool.false_ne_true (h.2.symm.trans h.1)

theorem separates.no_pair {m n : ℕ} (hm : separates m) (hn : separates n) :
    ¬ 521 ∣ m + n := by
  intro dvd
  have eq : n % 521 = (521 - m % 521) % 521 := by omega
  exact Bool.false_ne_true (hm.2.symm.trans (eq ▸ hn.1))

end ConductorDescent.Interval.Triangles
