/- All-unit labels on actual graph states. A nonzero third coordinate
   carries five zero-frequency and exactly six live labels. -/
module

public import BHT11SwapAllBase
public import Mathlib.Algebra.Field.ZMod

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section
attribute [local instance] fivePrime

/-- All-unit component labels separating zero and nonzero first frequencies. -/
abbrev Label := ((F × F) ⊕ (F × NZ)) ⊕ (NZ × (F ⊕ Option F))

/-- Separate the two slope classes at intercept one while retaining other intercepts. -/
@[expose] def tone (a m : F) : Option F :=
  if a = 1 ∧ m^2 ≠ 1 then none else some a

/-- Component label from the frequencies, the intercept at block four and its slope class. -/
@[expose] def label : State → Label
  | ⟨s,i,p,q⟩ =>
    if hp : p = 0 then
      if hq : q = 0 then .inl (.inl (s,i)) else .inl (.inr (i,⟨q,hq⟩))
    else
      .inr (⟨p,hp⟩, if q = 0 then .inl s else
        .inr (tone (s + q/p * (4-i)) (q/p)))

private theorem same_tone {a m n : F} (e : a = 1 → m^2 = n^2) :
    tone a m = tone a n := by
  by_cases h : a = 1
  · simp [tone,h,e h]
  · simp [tone,h]

private theorem secant {i j : F} (hj : j ≠ i) (s t : F) :
    tone (s + (perm i t - perm i s)/(j-i)*(4-i)) ((perm i t - perm i s)/(j-i)) =
      tone (t + (perm j t - perm j s)/(j-i)*(4-j)) ((perm j t - perm j s)/(j-i)) := by
  have hd := sub_ne_zero.mpr hj
  by_cases hi : i = 4
  · subst i
    have e : t + (t-s)/(j-4)*(4-j) = s := by
      calc
        _ = t - (t-s)/(j-4)*(j-4) := by ring
        _ = s := by rw [div_mul_cancel₀ _ hd, sub_sub_cancel]
    rw [ordinary hj t, ordinary hj s, e, sub_self, mul_zero, add_zero]
    apply same_tone
    intro hs
    subst s
    change ((twist t - twist 1)/(j-4))^2 = _
    rw [twist_one, div_pow, div_pow, twist_sq]
  rw [ordinary hi t, ordinary hi s]
  by_cases h : j = 4
  · subst j
    have e : s + (t-s)/(4-i)*(4-i) = t := by
      rw [div_mul_cancel₀ _ hd]
      ring
    rw [e, sub_self, mul_zero, add_zero]
    apply same_tone
    intro ht
    subst t
    have r : (1 - twist s)^2 = (1 - s)^2 := by
      calc
        _ = (twist s - 1)^2 := by ring
        _ = (s - 1)^2 := twist_sq s
        _ = _ := by ring
    change _ = ((twist 1 - twist s)/(4-i))^2
    rw [twist_one, div_pow, div_pow, r]
  rw [ordinary h t, ordinary h s]
  have e : s + (t-s)/(j-i)*(4-i) = t + (t-s)/(j-i)*(4-j) := by
    calc
      _ = s + (t-s)/(j-i)*(j-i) + (t-s)/(j-i)*(4-j) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd]; ring
  rw [e]

theorem stable {u : F} (hu : allUnits u) (s i t j : F) :
    label (left u s i t j) = label (right u s i t j) := by
  change u ≠ 0 at hu
  by_cases hs : t = s
  · subst t
    by_cases hj : j = i
    · subst j
      rfl
    · have hp := mul_ne_zero hu (sub_ne_zero.mpr hj)
      simp only [left,right,label,dite_eq_right hp,sub_self,mul_zero,ite_true]
  have live (k : F) : u * (perm k t - perm k s) ≠ 0 :=
    mul_ne_zero hu (sub_ne_zero.mpr (fun e => hs ((perm k).injective e)))
  by_cases hj : j = i
  · subst j
    simp only [left,right,label,sub_self,mul_zero,dite_true,dite_eq_right (live i)]
  have hd := sub_ne_zero.mpr hj
  have hp := mul_ne_zero hu hd
  have norm (x : F) : u*x/(u*(j-i)) = x/(j-i) := by
    apply (div_eq_iff hp).mpr
    rw [mul_left_comm (x/(j-i)) u, div_mul_cancel₀ _ hd]
  have e := secant hj s t
  simp only [left,right,label,dite_eq_right hp,ite_eq_right (live i),ite_eq_right (live j),norm,e]

end
end Butson.ShiftChart.Swap.Graph.All
