module

public import BHT11SwapLayer

import Mathlib.Algebra.Field.ZMod

public section

/- Decode literal vertices; the chart at p = 0 uses the current layer's
   permutation, including i = 4. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph.One
attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-- Labels for the zero first-frequency components of the single-twist graph. -/
abbrev Still := F × (F ⊕ NZ)
/-- Single-twist labels with seventeen return classes for each nonzero first frequency. -/
abbrev Labels := Still ⊕ (NZ × Fin 17)

/-- Use the permuted row site at zero second frequency and the frequency itself otherwise. -/
@[expose] def stillLabel (i y q : F) : Still :=
  (i, if h : q = 0 then Sum.inl y else Sum.inr ⟨q,h⟩)

/-- Move back to block four to read the return class of a moving state. -/
def movingLabel (p : NZ) (x i q : F) : Fin 17 :=
  if i = 4 then code x (sigma (sigma x - q)) else
    let s := x - ((i-4)/p.val)*q
    code s (s-q)

/-- Single-twist component label including both stationary and moving cases. -/
def label (v : State) : Labels :=
  if h : v.p = 0 then Sum.inl (stillLabel v.i (perm v.i v.s) v.q)
  else Sum.inr (⟨v.p,h⟩, movingLabel ⟨v.p,h⟩ v.s v.i v.q)

/-- State representing each single-twist label by a stationary site or a return witness. -/
@[expose] def rep : Labels → State
  | .inl (i, .inl y) => fixedLayer i y 0
  | .inl (i, .inr q) => fixedLayer i 0 q.val
  | .inr (p, l) => slot p (witness l).1 (witness l).2

theorem fixed_cover (x i q : F) :
    fixedLayer i (perm i x) q = ⟨x,i,0,q⟩ := by
  simp only [fixedLayer, Equiv.symm_apply_apply]

theorem label_fixed (i y q : F) :
    label (fixedLayer i y q) = Sum.inl (stillLabel i y q) := by
  simp only [label, fixedLayer, dite_true, Equiv.apply_symm_apply]

theorem label_slot (p : NZ) (s r : F) :
    label (slot p s r) = Sum.inr (p, code s r) := by
  rcases p with ⟨p,hp⟩
  have d : sigma s - (sigma s - sigma r) = sigma r := by ring
  simp only [label, slot, dite_eq_right hp, movingLabel, ite_true, d, sigma_twice]

theorem label_layer (p : NZ) (s r k : F) :
    label (layer p s r k) = Sum.inr (p, code s r) := by
  by_cases hk : k = 0
  · subst k
    rw [layer_zero, label_slot]
  rcases p with ⟨p,hp⟩
  have hi : 4 + k*p ≠ 4 := layer_ne ⟨p,hp⟩ hk
  have d : (4 + k*p - 4)/p = k := by
    apply (div_eq_iff hp).2
    ring
  have e : s + k*(s-r) - k*(s-r) = s := by ring
  have f : s - (s-r) = r := by ring
  rw [layer_pos _ s r k hk]
  simp only [label, dite_eq_right hp, movingLabel, ite_eq_right hi, d, e, f]

theorem step_label (v : State) : label (step v) = label v := by
  rcases v with ⟨x,i,p,q⟩
  by_cases hp : p = 0
  · subst p
    rw [← fixed_cover x i q, fixed_step, label_fixed, label_fixed]
    by_cases hq : q = 0
    · subst q
      rw [add_zero]
    · simp only [stillLabel, dite_eq_right hq]
  · obtain ⟨s,r,k,h⟩ := cover ⟨p,hp⟩ x i q
    change layer ⟨p,hp⟩ s r k = ⟨x,i,p,q⟩ at h
    rw [← h]
    by_cases hk : k = 0
    · subst k
      rw [layer_zero, step_slot, label_layer, label_slot, code_stable]
    · rw [step_layer _ s r k hk, label_layer, label_layer]

end Butson.ShiftChart.Swap.Graph.One
end
