module

public import BHSecantOrbitMotion

/-! The unit-one step connects all ordinary positions on a line. At first frequency
zero the same step visits every row whenever the second frequency is nonzero. -/

public section

namespace Butson.Secant.Orbit

open DirectionLaw DirectionLaw.Modes

variable {p : ℕ} [Fact p.Prime] {π : Equiv.Perm (ZMod p)} {U : Set (ZMod p)ˣ}
  (hU : 1 ∈ U) {f : State p → ℂ}

include hU

/-- At first frequency zero and fixed nonzero d each block is a single orbit. -/
theorem zero_line {F : Family p} (hf : f ∈ values F U) (t l : ZMod p)
    {d : ZMod p} (hd : d ≠ 0) :
    f (t, l, 0, d) = f (0, l, 0, d) := by
  let g (z : ZMod p) := f ((F l).symm (z * d), l, 0, d)
  have shift (z : ZMod p) : g (z - 1) = g z := by
    have a := hf 1 hU ((F l).symm (z * d), l, 0, d)
    rw [zero_step, sendT, Equiv.apply_symm_apply] at a
    unfold g
    rw [sub_mul]
    exact a
  have fixed (n : ℕ) : g n = g 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ, ← shift, add_sub_cancel_right, ih]
  have read (x : ZMod p) : f (x, l, 0, d) = g 0 := by
    have e := fixed ((F l x / d).val)
    unfold g at e
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, Equiv.symm_apply_apply] at e
  exact (read t).trans (read 0).symm

variable (hf : f ∈ values (blocks π) U)
include hf

/-- At nonzero first frequency every ordinary vertex shares its value with z = 1. -/
theorem ordinary_line (h : (ZMod p)ˣ) (c d : ZMod p) {z : ZMod p} (hz : z ≠ 0) :
    f (vertex h c z d) = f (vertex h c 1 d) := by
  have reduce (w : ZMod p) (hw : w ≠ 0) (hw' : w ≠ 1) :
      f (vertex h c (w - 1) d) = f (vertex h c w d) := by
    have a := hf 1 hU (vertex h c w d)
    rw [ordinary_step π h 1 c d hw hw'] at a
    exact a
  have aux (n : ℕ) (hn : n < p) (h₀ : 0 < n) :
      f (vertex h c n d) = f (vertex h c 1 d) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n = 0
      · simp [e]
      have hn' : (n : ZMod p) ≠ 0 := by
        rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt (by omega : n < p)]
        exact e
      have hne : ((n+1 : ℕ) : ZMod p) ≠ 0 := by
        rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hn]
        omega
      have one : ((n+1 : ℕ) : ZMod p) ≠ 1 := by simp [hn']
      rw [← reduce _ hne one, Nat.cast_succ, add_sub_cancel_right, ih (by omega) (by omega)]
  have e := aux z.val (ZMod.val_lt z) (Nat.pos_of_ne_zero ((ZMod.val_ne_zero z).mpr hz))
  rwa [ZMod.natCast_zmod_val] at e

/-- A special vertex is read by exiting from block zero with the unit-one step. -/
theorem special_line (h : (ZMod p)ˣ) (c n : ZMod p) :
    f (vertex h c 0 n) = f (vertex h c 1 (leave π c 1 n)) := by
  have a := hf 1 hU (vertex h c 0 n)
  rw [leave_step π] at a
  exact a.symm.trans (ordinary_line hU hf h c _ (neg_ne_zero.mpr one_ne_zero))

/-- Every invariant assignment induces a function respecting both edge orientations. -/
theorem line_stable (h : (ZMod p)ˣ) (c : ZMod p) :
    Stable π U c (fun d => f (vertex h c 1 d)) := by
  intro u hu d
  have hn : u.inv ≠ 0 := u⁻¹.ne_zero
  constructor
  · have a := hf u hu (vertex h c u.inv d)
    rw [enter_step π, special_line hU hf, ordinary_line hU hf h c d hn] at a
    exact a
  · have a := hf u hu (vertex h c 0 (entrance π c (-u) d))
    rw [leave_step π, leave_entrance, special_line hU hf, ordinary_line hU hf h c d
      (neg_ne_zero.mpr hn)] at a
    exact a.symm

end Butson.Secant.Orbit
