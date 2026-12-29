module

public import BHT10OrbitSlots
public import BHT10OrbitWeight
public import Mathlib.Data.Fintype.BigOperators

public section

/- Split the two deleted multipliers before summing. -/
noncomputable section

namespace BHT10.Physical

variable {K : Type*} [Field K]

theorem negative_ne (h2 : (2 : K) ≠ 0) : (-1 : K) ≠ 1 := by
  intro e
  apply h2
  calc
    2 = (1 : K) + 1 := by ring
    _ = (-1 : K) + 1 := by rw [e]
    _ = 0 := neg_add_cancel _

/-- Include a multiplier distinct from both signs in the full unit group. -/
def fromScale (u : Scale K) : Kˣ := Units.mk0 u.val u.property.1

/-- Assemble the unit group from the two signs and the remaining multipliers. -/
def joinSigns : Unit ⊕ Unit ⊕ Scale K → Kˣ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr u) => fromScale u

/-- Distinguish the elements one and minus one from the regular multipliers. -/
def readSigns [DecidableEq K] (u : Kˣ) : Unit ⊕ Unit ⊕ Scale K :=
  if h : u.val = 1 then .inl ()
  else if e : u.val = -1 then .inr (.inl ())
  else .inr (.inr ⟨u.val, u.ne_zero, h, e⟩)

/-- Split the unit group into the two sign cases and the regular scales. -/
def signedEquiv [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    (Unit ⊕ Unit ⊕ Scale K) ≃ Kˣ where
  toFun := joinSigns
  invFun := readSigns
  left_inv x := by
    rcases x with ⟨⟩ | (⟨⟩ | u)
    · change readSigns (1 : Kˣ) = _
      unfold readSigns
      rw [dite_eq_left (show (1 : Kˣ).val = 1 from rfl)]
    · change readSigns (-1 : Kˣ) = _
      unfold readSigns
      rw [dite_eq_right (show (-1 : Kˣ).val ≠ 1 from negative_ne h2),
        dite_eq_left (show (-1 : Kˣ).val = -1 from rfl)]
    · change readSigns (fromScale u) = _
      unfold readSigns
      rw [dite_eq_right (show (fromScale u).val ≠ 1 from u.property.2.1),
        dite_eq_right (show (fromScale u).val ≠ -1 from u.property.2.2)]
      rfl
  right_inv u := by
    unfold readSigns
    split
    · rename_i h
      exact Units.ext h.symm
    · split
      · rename_i e
        exact Units.ext e.symm
      · exact Units.ext rfl

theorem neg_order (h2 : (2 : K) ≠ 0) [Finite Kˣ] : orderOf (-1 : Kˣ) = 2 := by
  have hu : (-1 : Kˣ)^2 = 1 := by
    rw [pow_two]
    apply Units.ext
    change (-1 : K) * (-1) = 1
    ring
  have nh : orderOf (-1 : Kˣ) ≠ 1 := fun e =>
    negative_ne h2 (congrArg Units.val (orderOf_eq_one_iff.mp e))
  have ub := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one hu)
  have lb := orderOf_pos (-1 : Kˣ)
  omega

variable [Fintype K] [Fintype Kˣ] [DecidableEq K]

theorem signed_sum (h2 : (2 : K) ≠ 0) :
    (∑ u : Kˣ, weight u) = weight (1 : Kˣ) +
      (weight (-1 : Kˣ) + ∑ r : Slope K, weight (actor h2 r)) := by
  rw [← Equiv.sum_comp (signedEquiv h2) weight, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  have s := Equiv.sum_comp (scaleEquiv h2) (fun u => weight (fromScale u))
  exact congrArg (fun n => weight (1 : Kˣ) + (weight (-1 : Kˣ) + n)) s.symm

theorem layer_sum (h2 : (2 : K) ≠ 0) :
    cycleCount K = Fintype.card K +
      ((Fintype.card K - 1) + ∑ r : Slope K, weight (actor h2 r)) := by
  classical
  let := cycleType K
  have h := Fintype.card_congr (orbitPartition h2)
  unfold Slots at h
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma] at h
  have hn : Fintype.card (NZ K) = Fintype.card K - 1 := by
    have e := Fintype.card_subtype_compl (fun j : K => j = 0)
    rw [Fintype.card_subtype_eq] at e
    exact e
  rw [hn] at h
  exact h.trans (by simp only [weight, Layer, Nat.card_eq_fintype_card])

end BHT10.Physical
