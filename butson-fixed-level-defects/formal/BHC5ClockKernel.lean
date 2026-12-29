module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Ring

public section

/-! Elementary count for the diagonal of the signed Fourier letter.
Includes s = 0. No prime-power decomposition or sampled residues. -/

namespace Butson.SheetMeasure.Partial

variable {q : ℕ} [NeZero q]

theorem kernel_card (s : ℕ) :
    Fintype.card {m : ZMod q // (s : ZMod q) * m = 0} = Nat.gcd s q := by
  let d := Nat.gcd s q
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right s hq
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_right s q
  change q = d * a at ha
  have pa : 0 < a := Nat.pos_of_ne_zero (by
    intro zero
    rw [zero, mul_zero] at ha
    exact (Nat.ne_of_gt hq) ha)
  have criterion (m : ℕ) : (s : ZMod q) * (m : ZMod q) = 0 ↔ a ∣ m := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have k : q ∣ Nat.gcd (s * m) (q * m) :=
        Nat.dvd_gcd h ⟨m, rfl⟩
      rw [Nat.gcd_mul_right] at k
      change q ∣ d * m at k
      rw [ha] at k
      exact Nat.dvd_of_mul_dvd_mul_left hd k
    · rintro ⟨j, hj⟩
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_left s q
      change s = d * b at hb
      refine ⟨b * j, ?_⟩
      calc
        s * m = (d * b) * (a * j) := congrArg₂ Nat.mul hb hj
        _ = (d * a) * (b * j) := by ring
        _ = q * (b * j) := congrArg (fun z => z * (b * j)) ha.symm
  have small (j : Fin d) : a * j.val < q := by
    calc
      _ < a * d := Nat.mul_lt_mul_of_pos_left j.isLt pa
      _ = q := (Nat.mul_comm a d).trans ha.symm
  let f : Fin d → {m : ZMod q // (s : ZMod q) * m = 0} := fun j =>
    ⟨((a * j.val : ℕ) : ZMod q), (criterion _).mpr ⟨j.val, rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrArg (fun m : {m : ZMod q // (s : ZMod q) * m = 0} => m.1.val) eq
    change (((a * i.val : ℕ) : ZMod q).val) = (((a * j.val : ℕ) : ZMod q).val) at e
    rw [ZMod.val_natCast_of_lt (small i), ZMod.val_natCast_of_lt (small j)] at e
    exact Fin.ext (Nat.mul_left_cancel pa e)
  have sur : Function.Surjective f := by
    intro m
    have ok : (s : ZMod q) * (m.1.val : ZMod q) = 0 := by
      rw [ZMod.natCast_zmod_val]
      exact m.2
    obtain ⟨j, hj⟩ := (criterion _).mp ok
    have lt : j < d := by
      by_contra fail
      have le : q ≤ m.1.val := by
        calc
          _ = a * d := ha.trans (Nat.mul_comm d a)
          _ ≤ a * j := Nat.mul_le_mul_left _ (le_of_not_gt fail)
          _ = _ := hj.symm
      exact not_le.mpr (ZMod.val_lt m.1) le
    refine ⟨⟨j, lt⟩, Subtype.ext ?_⟩
    change ((a * j : ℕ) : ZMod q) = m.1
    rw [← hj, ZMod.natCast_zmod_val]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans
    (Fintype.card_fin d)

end Butson.SheetMeasure.Partial
