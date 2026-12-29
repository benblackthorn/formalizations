module

public import Order25LinesStatement
import Order25LinesMoves
import Mathlib.Tactic.Ring

/-! Recover common cyclic increments from column differences and integrate them along the
cycle. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {B : Chart} {R : Equiv.Perm Axis} {a v : Axis → F}

/-- The difference of a translation word at positions one and zero of fibre k. -/
def delta (v : Axis → F) (k : F) : F := v (k,1) - v (k,0)

/-- For every row the increment of πₖ is the difference of the two column multipliers. -/
theorem direction_step
    (ha : ∀ i j, A B (R i) j = A B i j + v j + a i)
    (i : Axis) (k : F) :
    B.π k (R i).1 = B.π k i.1 + delta v k := by
  calc
    _ = A B (R i) (k,1) - A B (R i) (k,0) := by simp only [A]; ring
    _ = _ := by rw [ha,ha]; simp only [A,delta]; ring

/-- Vanishing at even one slot would force the original multiplier
    to belong to the standard line, including its actual base value. -/
theorem all_nonzero
    (ha : ∀ i j, A B (R i) j = A B i j + v j + a i)
    (hv : v (0,0) = 0)
    (hn : ¬ ∃ c : F, ∀ j : Axis, v j = c*j.1) (k : F) :
    delta v k ≠ 0 := by
  intro hk
  have he := direction_step ha (0,0) k
  rw [hk,add_zero] at he
  have hr : (R (0,0)).1 = 0 := (B.π k).injective he
  have hz : a (0,0) = 0 := by
    calc
      _ = A B (R (0,0)) (0,0) - A B (0,0) (0,0) := by
        rw [ha (0,0) (0,0),hv]
        ring
      _ = _ := by simp [A,hr]
  apply hn
  refine ⟨(R (0,0)).2,?_⟩
  intro j
  calc
    v j = A B (R (0,0)) j - A B (0,0) j := by rw [ha,hz]; ring
    _ = _ := by simp only [A,hr]; ring

/-- A single permutation of all five labels conjugates the first-row
    action to t ↦ t+1, for every original z at once. -/
theorem common_cycle
    (ha : ∀ i j, A B (R i) j = A B i j + v j + a i)
    (hd : delta v 0 ≠ 0) :
    ∃ l : Equiv.Perm F, ∀ i : Axis, l (R i).1 = l i.1 + 1 := by
  refine ⟨(B.π 0).trans (aff (delta v 0)⁻¹ 0 (inv_ne_zero hd)),?_⟩
  intro i
  change (delta v 0)⁻¹ * B.π 0 (R i).1 + 0 =
    (delta v 0)⁻¹ * B.π 0 i.1 + 0 + 1
  rw [direction_step ha i 0,mul_add,inv_mul_cancel₀ hd]
  ring

/-- Integrate the actual constant step on all five labels. -/
theorem integrate (l : Equiv.Perm F) (u z : F → F) (d : F)
    (hl : ∀ s, l (u s) = l s + 1) (hz : ∀ s, z (u s) = z s + d) (s : F) :
    z s = d*l s + z (l.symm 0) := by
  have step (t : F) : z (l.symm (t+1)) = z (l.symm t) + d := by
    have hr : l.symm (t+1) = u (l.symm t) := by
      apply l.injective
      rw [l.apply_symm_apply,hl,l.apply_symm_apply]
    rw [hr,hz]
  have hn (n : ℕ) : z (l.symm (n : F)) = d*(n : F) + z (l.symm 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,step,ih]; ring
  simpa only [ZMod.natCast_zmod_val,Equiv.symm_apply_apply] using hn (l s).val

end LegendrePairs.Order25.Lines
