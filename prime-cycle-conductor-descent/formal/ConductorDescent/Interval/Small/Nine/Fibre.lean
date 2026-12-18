module

public import ConductorDescent.Interval.Small.Nine.Block

/-!
# Reading the three individual lag masks
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

variable {b m d w : ℕ}

theorem loc_lt {i : ℕ} (hi : i < 3) (b j : ℕ) : loc b i j < 9 := by
  unfold loc
  split <;> omega

/-- Probe value for one step inside the oriented fibre i, starting at position j. -/
@[expose]
def sameAt (f : ℕ → ℕ) (b i j : ℕ) : ℤ :=
  entry probeWeight (f (loc b i j)) (f (loc b i (j+1)))

/-- Probe value for the step to the next fibre with lateral shift w. -/
@[expose]
def acrossAt (f : ℕ → ℕ) (b m d w i j : ℕ) : ℤ :=
  entry probeWeight (f (loc b i j))
    (f (loc b ((i+1)%3) (j + coordinate m d i + w)))

theorem Charge.fiber (f : ℕ → ℕ) (i j : Fin 3) :
    Charge f (NineSites.fiber b m d w (3*i.val+j.val))
      (19 * sameAt f b i.val j.val + 127 * acrossAt f b m d w i.val j.val +
        977 * acrossAt f b m d (w+1) i.val j.val) 1123 := by
  have hi := loc_lt i.isLt b
  have hr := loc_lt (Nat.mod_lt (i.val+1) (by decide : 0 < 3)) b
  rw [NineSites.fiber, show (3*i.val+j.val)/3 = i.val by omega,
    show (3*i.val+j.val)%3 = j.val by omega]
  unfold sameAt acrossAt
  rw [← Nat.add_assoc _ w 1]
  have h := ((Charge.scale 19 (Charge.one f (hi j.val) (hi (j.val+1)))).add
    (Charge.scale 127 (Charge.one f (hi j.val) (hr (j.val + coordinate m d i.val + w))))).add
    (Charge.scale 977 (Charge.one f (hi j.val) (hr (j.val + coordinate m d i.val + w + 1))))
  push_cast at h
  exact h

theorem expandGrid (g : ℕ → ℕ) :
    nine g = ∑ i : Fin 3, ∑ j : Fin 3, g (3*i.val+j.val) := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero, add_assoc, nine]
  rfl

/-- Corrected sum for one step inside each of the three fibres. -/
@[expose]
def internal (f : ℕ → ℕ) (b : ℕ) : ℤ :=
  probeWeight 0 + ∑ i : Fin 3, ∑ j : Fin 3, sameAt f b i.val j.val

/-- Corrected sum for steps to the next fibre using the shift w. -/
@[expose]
def external (f : ℕ → ℕ) (b m d w : ℕ) : ℤ :=
  probeWeight 0 + ∑ i : Fin 3, ∑ j : Fin 3, acrossAt f b m d w i.val j.val

/-- Combine the internal lag and two successive lifts with weights 19, 127 and 977. -/
@[expose]
def combined (f : ℕ → ℕ) (b m d w : ℕ) : ℤ :=
  19 * internal f b + 127 * external f b m d w + 977 * external f b m d (w+1)

theorem lift_read (f : ℕ → ℕ) :
    (dot (matrix f) (nine (fiber b m d w)) : ℤ) =
      combined f b m d w - 1123 * probeWeight 0 + 10107 * 1073741824 := by
  have h := (Charge.sum _ _ _ fun i => Charge.sum _ _ _
    (Charge.fiber (b := b) (m := m) (d := d) (w := w) f i)).read (by decide)
  rw [expandGrid, h, combined, internal, external, external]
  simp only [sum_add_distrib, ← mul_sum]
  push_cast
  ring

end ConductorDescent.Interval.Small.NineSites
