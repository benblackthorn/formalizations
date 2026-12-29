module

import Cyc22LiveMove
public import Cyc22L198MaskLine

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (coeff subFourier wave ExactSupport Lines freqZeros Live roster)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected reflectedComplement wave_inverse wave_reverse wave_read u0)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags (K dim read_rank)
open CompareAtlas (primitive)
noncomputable section
variable {I V : Finset G} {w h : Vec} {d : Weight}

/-- Forward transform for the distinguished twenty-second root. -/
abbrev F (x : Vec) : Vec := fwd zeta x
/-- Reflected transform for the distinguished twenty-second root. -/
abbrev R (x : Vec) : Vec := reflected zeta x

theorem F_read (x : Vec) : F x = wave zeta x := wave_read zeta x
theorem FR (x : Vec) : F (R x) = x := wave_inverse primitive x
theorem reverse_forward (x : Vec) : R (F x) = x := wave_reverse primitive x

theorem F_inj : Function.Injective F := by
  intro x y e
  exact (reverse_forward x).symm.trans ((congrArg R e).trans (reverse_forward y))

theorem F_smul (a : ℂ) (x : Vec) : F (a • x) = a • F x := by
  funext i
  rw [F_read, F_read]
  change (∑ j : G, coeff zeta i j * (a * x j)) =
    a * (∑ j : G, coeff zeta i j * x j)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem F_zero : F 0 = 0 := by
  rw [F_read]
  funext i
  simp [wave]

theorem F_neg (x : Vec) : F (-x) = -F x := by
  simpa only [neg_one_smul] using F_smul (-1) x

theorem R_smul (a : ℂ) (x : Vec) : R (a • x) = a • R x := by
  apply F_inj
  rw [FR, F_smul, FR]

theorem R_zero_iff (x : Vec) (i : G) : R x i = 0 ↔ F x (-i) = 0 := by
  change F x (-i) / 22 = 0 ↔ _
  have nz : (22 : ℂ) ≠ 0 := by norm_num
  constructor
  · intro e
    exact (div_mul_cancel₀ _ nz).symm.trans
      ((congrArg (fun a : ℂ => a * 22) e).trans (zero_mul _))
  intro e
  rw [e, zero_div]

theorem F_squared_zero (x : Vec) (j : G) :
    F (F x) j = 0 ↔ x (-j) = 0 := by
  have e := R_zero_iff (F x) (-j)
  rw [reverse_forward, neg_neg] at e
  exact e.symm

theorem time_form (i : G) (x : Vec) : form (.inl i) x = x i := by
  simp [form, coefficient, ite_mul]

theorem freq_form (j : G) (x : Vec) : form (.inr j) x = F x j := by
  rw [F_read]; rfl

theorem common_iff :
    commonZero (address (I,V)) (F w) ↔ w ∈ K zeta I V := by
  constructor
  · intro c
    constructor
    · intro j hj
      have hz : -j ∈ freqZeros V := (in_freqZeros _ _).mpr (by simpa only [neg_neg] using hj)
      have eq := c (.inr (-j)) hz
      rw [freq_form, F_squared_zero, neg_neg] at eq
      exact eq
    intro i hi
    exact (time_form i (F w)).symm.trans (c (.inl i) hi)
  intro hw m hm
  rcases m with i | j
  · exact (time_form i (F w)).trans (hw.2 i hm)
  rw [freq_form, F_squared_zero]
  exact hw.1 (-j) ((in_freqZeros V j).mp hm)

theorem zeros_iff :
    zerosAt (address (I,V)) (F w) ↔
    ExactSupport w V ∧ ExactSupport (wave zeta w) Iᶜ := by
  rw [← F_read]
  constructor
  · intro z
    constructor
    · intro i
      have e := z (.inr (-i))
      change form (.inr (-i)) (F w) = 0 ↔ -i ∈ freqZeros V at e
      rw [freq_form, F_squared_zero, in_freqZeros, neg_neg] at e
      exact (not_congr e).trans not_not
    intro i
    have e := z (.inl i)
    rw [time_form] at e
    simpa only [ne_eq, selected, address, Finset.mem_compl] using not_congr e
  rintro ⟨u,v⟩ (i | j)
  · rw [time_form]
    simpa only [ne_eq, selected, address, Finset.mem_compl, not_not] using not_congr (v i)
  change form (.inr j) (F w) = 0 ↔ j ∈ freqZeros V
  rw [freq_form,F_squared_zero,in_freqZeros]
  simpa only [ne_eq, not_not] using not_congr (u (-j))

end
end RF.CyclicRootRoles.At22.Literal
