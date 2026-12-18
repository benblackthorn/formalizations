module

public import ConductorDescent.Interval.LastUniform
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.AssemblyBags

/-!
# Alignment at both even orders

The singleton belongs to the positive row. The added
occurrence in the negative row belongs to a full cycle, so
another occurrence has the same power. Thus the common
label of the actual sites in either case is one.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
private theorem anchor (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (l : Triple k q A) :
    0 < powerCount 1001 1 (rowBag A) := by
  obtain ⟨X, adj, parts⟩ := l.form
  have unit : powerCount 1001 1 {1} = 1 := by simp [powerCount]
  rcases adj with ⟨_, rfl⟩ | ⟨_, eq⟩
  · obtain ⟨_, a, _, _, ⟨_, _, b, _, c, _, rfl⟩, eq⟩ := parts
    have := shape n l
    have d : q ∣ 1001 := by rcases show q = 11 ∨ q = 13 by omega with rfl | rfl <;> decide
    have x := SmallNorm.count_collapsed (by decide : Nat.Prime 7) (by decide : 7 ∣ 1001) a 1
    have y := SmallNorm.count_collapsed (by decide : Nat.Prime 7) (by decide : 7 ∣ 1001) b 1
    have z := SmallNorm.count_collapsed l.prime d c 1
    have count := congrArg (powerCount 1001 1) eq
    rw [Assembly.completed, ← Multiset.singleton_add, powerCount_add, unit,
      powerCount_add, powerCount_add] at count
    omega
  rw [eq, powerCount_add, unit]
  omega

theorem alphabet (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (pair : (A, B) ∈ legendrePairs k G)
    (l : Triple k q A) (d : Triple k r B) : IsRow 1001 A := by
  have pos := anchor n l
  obtain ⟨z, hz, power⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp pos)
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hz
  exact fun y => (uniform ko least n pair l d y x).trans power

end ConductorDescent.Interval.Last
