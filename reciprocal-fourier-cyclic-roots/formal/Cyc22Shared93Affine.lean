module

public import Cyc22Shared93OrbitClaim
public import Cyc22PrimeInterpolation

import Mathlib.Algebra.Field.ZMod

public section

namespace Cyc22.Shared93.Orbit

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private def address (i : Site) : Bool × Key := (i.val % 2 == 1, (i.val : Key))

private theorem decode (i : Site) : label (address i).1 (address i).2 = i := by
  revert i
  decide

theorem same_label (b d : Bool) (x y : Key) :
    label b x = label d y ↔ b = d ∧ x = y := by
  have h : ∀ a : Bool, ∀ z : Key, address (label a z) = (a,z) := by decide
  constructor
  · intro e
    have p := congrArg address e
    rw [h, h] at p
    exact ⟨congrArg Prod.fst p, congrArg Prod.snd p⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem address_cases (i : Site) : ∃ b : Bool, ∃ x : Key, i = label b x :=
  ⟨_, _, (decode i).symm⟩

private def bitPart (b : Bool) : Site := if b then 11 else 0
private def keyPart (x : Key) : Site := 12 * (x.val : Site)

private theorem parts (b : Bool) (x : Key) : label b x = bitPart b + keyPart x := by
  cases b <;> simp [label, digit, bitPart, keyPart]

private theorem strip (n : ℕ) : (12 : Site) * ((n % 11 : ℕ) : Site) = 12 * (n : Site) := by
  have h : ((n % 11 : ℕ) : Site) + 11 * ((n / 11 : ℕ) : Site) = (n : Site) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun m : ℕ => (m : Site)) (Nat.mod_add_div n 11)
  rw [← h, mul_add, ← mul_assoc, show (12 : Site) * 11 = 0 by decide, zero_mul, add_zero]

private theorem plus_key (x y : Key) : keyPart (x+y) = keyPart x + keyPart y := by
  unfold keyPart
  rw [ZMod.val_add, strip, Nat.cast_add, mul_add]

private theorem times_key (x y : Key) : keyPart (x*y) = keyPart x * keyPart y := by
  unfold keyPart
  rw [ZMod.val_mul, strip, Nat.cast_mul]
  calc
    _ = ((12 : Site)*12) * ((x.val : Site) * (y.val : Site)) := by
      rw [show (12 : Site)*12 = 12 by decide]
    _ = _ := by ring

private theorem cross (b : Bool) (x : Key) : bitPart b * keyPart x = 0 := by
  unfold keyPart
  rw [← mul_assoc, show bitPart b * 12 = 0 by cases b <;> decide, zero_mul]

theorem lift_label (b : Bool) (g : Code) (d : Bool) (x : Key) :
    lift b g (label d x) = label (bitAt b d) (g.2.val * x + g.1) := by
  have b1 : bitPart true * bitPart d = bitPart d := by cases d <;> decide
  have b2 : bitPart (bitAt b d) = bitPart b + bitPart d := by
    cases b <;> cases d <;> decide
  have cr : keyPart g.2.val * bitPart d = 0 := by rw [mul_comm, cross]
  simp only [lift, slope, parts, plus_key, times_key, b2, add_mul, mul_add, b1, cross, cr]
  ring

theorem slope_unit (g : Code) : ∃ w : Site, slope g * w = 1 := by
  refine ⟨label true g.2.val⁻¹, ?_⟩
  have h := lift_label false (0, g.2) true g.2.val⁻¹
  change slope g * label true g.2.val⁻¹ + label false 0 =
    label true (g.2.val * g.2.val⁻¹ + 0) at h
  rw [show label false 0 = 0 by decide, add_zero, mul_inv_cancel₀ g.2.property,
      add_zero, show label true 1 = 1 by decide] at h
  exact h

theorem inject_lift (b : Bool) (g : Code) : Function.Injective (lift b g) := by
  obtain ⟨w, hw⟩ := slope_unit g
  intro i j he
  have h : slope g * i = slope g * j := add_right_cancel he
  calc
    i = (slope g * w) * i := by rw [hw, one_mul]
    _ = w * (slope g * i) := by ring
    _ = w * (slope g * j) := by rw [h]
    _ = (slope g * w) * j := by ring
    _ = j := by rw [hw, one_mul]

end Cyc22.Shared93.Orbit
