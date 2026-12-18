module

public import ConductorDescent.Applications.PentagonProject

/-!
# Lifting a map on pentagon labels

For a multiplier prime to five, read a letter as its projected
digit and its label. A label map fixing zero preserves complete rows.
To preserve the pooled counts it suffices to respect the label
differences that actually occur.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The label of a full digit. -/
@[expose]
def label (q : ℕ) : Digit q →+* ZMod q :=
  ZMod.castHom (dvd_mul_left q 5) (ZMod q)

variable {q r : ℕ} [NeZero q] [NeZero r]

theorem label_eq {x y : Digit q} : 5*x = 5*y ↔ label q x = label q y := by
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
    ← Nat.cast_ofNat (R := Digit q) (n := 5), ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left_cancel_iff' (by decide)

theorem label_zero {x : Digit q} : 5*x = 0 ↔ label q x = 0 := by
  simpa only [mul_zero, map_zero] using (label_eq (x := x) (y := 0))

theorem read_digit (hq : q.Coprime 5) (x : Digit q) :
    ZMod.chineseRemainder hq.symm x = (reduce q x, label q x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  rfl

/-- Leave the projected fifth-root digit in place and change the label. -/
@[expose]
def lift (hr : r.Coprime 5) (f : ZMod q → ZMod r) (x : Digit q) : Digit r :=
  (ZMod.chineseRemainder hr.symm).symm (reduce q x, f (label q x))

variable {hr : r.Coprime 5} {f : ZMod q → ZMod r}

omit [NeZero q] in
theorem lift_iff {a : Digit q} {b : Digit r} :
    lift hr f a = b ↔ reduce q a = reduce r b ∧ f (label q a) = label r b := by
  rw [lift, RingEquiv.symm_apply_eq, read_digit hr, Prod.mk.injEq]

omit [NeZero q] in
theorem lift_label (a : Digit q) : label r (lift hr f a) = f (label q a) :=
  (lift_iff.mp rfl).2.symm

theorem transfer (hq : q.Coprime 5) (hr : r.Coprime 5) (h : f 0 = 0) :
    Transfer (lift hr f) := by
  refine ⟨lift_iff.mpr (by simp [h]), fun b c hc => ?_⟩
  have hh : 5*reduce r b = 5*reduce r c := by
    have hz : (5 : Digit 1) = 0 := by decide
    rw [hz, zero_mul, zero_mul]
  obtain ⟨z,hz,hs⟩ := (reduce_transfer hq).move _ _ hh
  refine ⟨z,hz,fun d => ?_⟩
  rw [lift_iff, lift_iff, hs, map_add, label_zero.mp hz, add_zero, label_eq.mp hc]

omit [NeZero q] in
theorem respects {u : Word q}
    (h : ∀ i j, f (label q (u i) - label q (u j)) = f (label q (u i)) - f (label q (u j))) :
    Respects (lift hr f) u := by
  intro i j
  have hm (d : Digit q) : reduce r (lift hr f d) = reduce q d :=
    (lift_iff.mp rfl).1.symm
  rw [lift_iff, map_sub, map_sub, hm, hm, map_sub, map_sub, lift_label, lift_label, h]
  exact ⟨rfl,rfl⟩

end ConductorDescent.Census24.OddLabels
