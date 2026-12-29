module

public import BHT11SwapGraph
public import BHPrimeFiveFact

import Mathlib.Algebra.Field.ZMod

public section

/- Symbolic orientation and a path of at most four ordinary steps. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph.One
attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-- Advance a vertex by the identity-twist edge, adjusting the second frequency at the new block. -/
def step (x : State) : State :=
  let t := (perm x.i).symm (x.q + perm x.i x.s)
  ⟨t, x.i + x.p, x.p, perm (x.i + x.p) t - perm (x.i + x.p) x.s⟩

theorem step_at (s i p q t : F) (h : perm i t - perm i s = q) :
    step ⟨s,i,p,q⟩ = ⟨t,i+p,p,perm (i+p) t - perm (i+p) s⟩ := by
  have ht : (perm i).symm (q + perm i s) = t := by
    rw [← h, sub_add_cancel, Equiv.symm_apply_apply]
  simp only [step, ht]

theorem step_edge (x : State) : Path single x (step x) := by
  rcases x with ⟨s,i,p,q⟩
  let t := (perm i).symm (q + perm i s)
  have h : perm i t - perm i s = q := by
    simp only [t, Equiv.apply_symm_apply]
    ring
  rw [step_at s i p q t h]
  have hp : i + p - i = p := by ring
  simpa only [left, right, one_mul, hp, h] using
    (Path.edge (U := single) (u := 1) rfl s i t (i+p))

theorem step_left (s i t j : F) :
    step (left 1 s i t j) = right 1 s i t j := by
  have hj : i + (j-i) = j := by ring
  simp only [left, right, one_mul]
  rw [step_at s i (j-i) _ t rfl, hj]

theorem end_path (f : F → State)
    (n : ∀ k : F, k ≠ 0 → step (f k) = f (k+1)) (k : F) :
    Path single (f k) (f 0) := by
  have e (a : F) (ha : a ≠ 0) : Path single (f a) (f (a+1)) := by
    rw [← n a ha]
    exact step_edge _
  have h4 : Path single (f 4) (f 0) := by
    simpa only [show (4 : F) + 1 = 0 by decide] using e 4 (by decide)
  have h3 : Path single (f 3) (f 0) := (e 3 (by decide)).trans h4
  have h2 : Path single (f 2) (f 0) := (e 2 (by decide)).trans h3
  have h1 : Path single (f 1) (f 0) := (e 1 (by decide)).trans h2
  have cases5 : ∀ a : F, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  rcases cases5 k with rfl | rfl | rfl | rfl | rfl
  · exact Path.refl _
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Stationary first-frequency state with a prescribed permuted row site. -/
@[expose] def fixedLayer (i y q : F) : State := ⟨(perm i).symm y,i,0,q⟩

theorem fixed_step (i y q : F) :
    step (fixedLayer i y q) = fixedLayer i (y+q) q := by
  have h : perm i ((perm i).symm (y+q)) - perm i ((perm i).symm y) = q := by
    simp only [Equiv.apply_symm_apply]
    ring
  unfold fixedLayer
  rw [step_at _ _ _ _ _ h, add_zero, h]

theorem fixed_path (i y q : F) (hq : q ≠ 0) :
    Path single (fixedLayer i y q) (fixedLayer i 0 q) := by
  have h := end_path (fun k => fixedLayer i (k*q) q) (by
    intro k _
    rw [fixed_step, add_mul, one_mul]) (y/q)
  simpa only [div_mul_cancel₀ _ hq, zero_mul] using h

end Butson.ShiftChart.Swap.Graph.One
end
