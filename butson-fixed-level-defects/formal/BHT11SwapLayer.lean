module

public import BHT11SwapReturn
public import BHT11SwapStep

import Mathlib.Algebra.Field.ZMod

public section

/- p ≠ 0: parameter k is the actual layer displacement divided by p.
   The k ≠ 0 chart is indexed by its upcoming section visit. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph.One
attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-- State in block four with second frequency given by a difference of permuted sites. -/
@[expose] def slot (p : NZ) (s r : F) : State := ⟨s,4,p.val,sigma s - sigma r⟩

/-- Parametrize the five successive blocks starting at the exceptional state. -/
def layer (p : NZ) (s r k : F) : State :=
  if k = 0 then slot p s r else ⟨s+k*(s-r),4+k*p.val,p.val,s-r⟩

theorem layer_zero (p : NZ) (s r : F) : layer p s r 0 = slot p s r :=
  ite_eq_left rfl

theorem layer_ne (p : NZ) {k : F} (hk : k ≠ 0) : 4 + k*p.val ≠ 4 := by
  intro h
  have e : 4 + k*p.val = 4 + (0 : F) := by rw [add_zero]; exact h
  exact (mul_ne_zero hk p.property) (add_left_cancel e)

theorem layer_pos (p : NZ) (s r k : F) (hk : k ≠ 0) :
    layer p s r k = ⟨s+k*(s-r),4+k*p.val,p.val,s-r⟩ := ite_eq_right hk

theorem step_layer (p : NZ) (s r k : F) (hk : k ≠ 0) :
    step (layer p s r k) = layer p s r (k+1) := by
  let i : F := 4 + k*p.val
  let x := s + k*(s-r)
  let y := s + (k+1)*(s-r)
  have hi : i ≠ 4 := layer_ne p hk
  have d : y - x = s - r := by unfold x y; ring
  have h : perm i y - perm i x = s - r := by
    rw [ordinary hi, ordinary hi, d]
  have hj : i + p.val = 4 + (k+1)*p.val := by unfold i; ring
  rw [layer_pos p s r k hk]
  change step ⟨x,i,p.val,s-r⟩ = _
  rw [step_at x i p.val (s-r) y h, hj]
  by_cases hz : k+1 = 0
  · have hy : y = s := by simp [y, hz]
    have hx : x = r := by
      calc
        x = y - (y - x) := by ring
        _ = r := by rw [d, hy]; ring
    rw [hz, layer_zero, hy, hx, zero_mul, add_zero, exceptional, exceptional]
    rfl
  · have hj' := layer_ne p hz
    rw [layer_pos p s r (k+1) hz, ordinary hj', ordinary hj', d]

theorem step_slot (p : NZ) (s r : F) :
    step (slot p s r) = layer p s (ret s r) 1 := by
  have h : perm 4 (turn s r) - perm 4 s = sigma s - sigma r := by
    rw [exceptional, exceptional, turn_value]
  have hi : 4 + p.val ≠ 4 := by
    simpa only [one_mul] using layer_ne p (k := 1) (by decide)
  have ht : s + 1*(s - ret s r) = turn s r := by rw [ret_value]; ring
  unfold slot
  rw [step_at s 4 p.val _ _ h, layer_pos p s (ret s r) 1 (by decide),
    ht, one_mul, ordinary hi, ordinary hi, ret_value]

theorem layer_path (p : NZ) (s r k : F) :
    Path single (layer p s r k) (slot p s r) := by
  have h := end_path (layer p s r) (step_layer p s r) k
  rw [layer_zero] at h
  exact h

theorem return_path (p : NZ) (s r : F) :
    Path single (slot p s r) (slot p s (ret s r)) := by
  have h := step_edge (slot p s r)
  rw [step_slot] at h
  exact h.trans (layer_path p s (ret s r) 1)

theorem cover (p : NZ) (x i q : F) :
    ∃ s r k : F, layer p s r k = ⟨x,i,p.val,q⟩ := by
  by_cases hi : i = 4
  · subst i
    refine ⟨x, sigma (sigma x - q), 0, ?_⟩
    rw [layer_zero]
    simp only [slot, sigma_twice, sub_sub_cancel]
  · let k := (i-4)/p.val
    have hi' : 4 + k*p.val = i := by
      unfold k
      rw [div_mul_cancel₀ _ p.property]
      ring
    have hk : k ≠ 0 := by
      intro e
      apply hi
      rw [← hi', e, zero_mul, add_zero]
    let s := x - k*q
    let r := s - q
    have he : s - r = q := by unfold r; ring
    have hs : s + k*q = x := by unfold s; ring
    refine ⟨s,r,k,?_⟩
    rw [layer_pos p s r k hk, he, hs, hi']

end Butson.ShiftChart.Swap.Graph.One
end
