module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Topology.Defs.Basic

public section

/- The signed sector at tick t is t modulo 4. The clocked subgroup is
   the graph of this homomorphism, not a product with another free sign. -/
namespace Butson.EightMoment.PeakBridge

variable {q : ℕ} [NeZero q]

/-- Reduce the additive clock modulo four when its period is a multiple of four. -/
@[expose] def label (h : 4 ∣ q) : Fin q →+ Fin 4 where
  toFun t := ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩
  map_zero' := by
    apply Fin.ext
    change (0 : Fin q).val % 4 = (0 : Fin 4).val
    simp
  map_add' a b := by
    apply Fin.ext
    change (a+b).val % 4 =
      (⟨a.val % 4, Nat.mod_lt _ (by decide)⟩ +
       ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4).val
    rw [Fin.val_add, Fin.val_add, Nat.mod_mod_of_dvd _ h, Nat.add_mod]

theorem label_four (t : Fin 4) : label (Nat.dvd_refl 4) t = t :=
  Fin.ext (Nat.mod_eq_of_lt t.isLt)

/-- Continuous angle and finite clock coordinates realizing every pair of values. -/
structure Coordinates (G D : Type) [Group G] [Group D] [TopologicalSpace G]
    [TopologicalSpace D] (n : ℕ) [NeZero n] where
  /-- Multiplicative map giving the continuous part of the action. -/
  angle : G →* D
  /-- The angle map is continuous in the group topology. -/
  cont : Continuous angle
  /-- Finite additive coordinate of the group element. -/
  tick : G → Fin n
  /-- Every set of clock labels has open inverse image. -/
  open_tick (s : Set (Fin n)) : IsOpen (tick ⁻¹' s)
  /-- Group multiplication adds the two clock labels. -/
  step (g g' : G) : tick (g*g') = tick g + tick g'
  /-- Each angle is realized together with each prescribed clock value. -/
  cover (x : D) (t : Fin n) : ∃ g : G, angle g = x ∧ tick g = t

namespace Coordinates

variable {G D : Type} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
    (c : Coordinates G D q)

end Coordinates
end Butson.EightMoment.PeakBridge
