module

public import BHP3ListedGap

public section

namespace BHP3Rect.Spectrum.Listed
open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Rotations BHT4Rotation

/-- Phase slot encoding the triple, root index and reciprocal choice. -/
@[expose] def slot (d : Dir) : Slot := .phase d.1.1 d.2 d.1.2

theorem slot_faithful : Function.Injective slot := by
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,e⟩,j⟩ h
  change Slot.phase a i b = Slot.phase c j e at h
  cases h
  rfl

variable {z : ℂ}

theorem param_sq (hz : IsPrimitiveRoot z 5) (u : Route) : param z u ^ 2 ≠ 1 := by
  rcases u with ⟨b,c⟩
  cases b <;> cases c <;> intro h
  · exact (by decide : ¬ ((5 : ℕ) ∣ 2)) (hz.dvd_of_pow_eq_one 2 h)
  · change (z^4)^2 = 1 at h
    rw [← pow_mul] at h
    exact (by decide : ¬ ((5 : ℕ) ∣ 8)) (hz.dvd_of_pow_eq_one 8 h)
  · change (z^2)^2 = 1 at h
    rw [← pow_mul] at h
    exact (by decide : ¬ ((5 : ℕ) ∣ 4)) (hz.dvd_of_pow_eq_one 4 h)
  · change ((z^2)^4)^2 = 1 at h
    rw [← pow_mul, ← pow_mul] at h
    exact (by decide : ¬ ((5 : ℕ) ∣ 16)) (hz.dvd_of_pow_eq_one 16 h)

theorem to_slot (hz : z^5 = 1) (r w : Fin 3 → ℂ) (d : Dir) (b : Bool) :
    (moving z r w d b)^10 = (reading r w (slot d))^10 := by
  cases b
  · rfl
  · change (param z d.1 ^ 2 * line r w d.1 d.2)^10 = (line r w d.1 d.2)^10
    have h : (param z d.1 ^ 2)^10 = 1 := by
      rw [show (10 : ℕ) = 5*2 by decide, pow_mul,
        fifth_power (param_fifth hz d.1) 2, one_pow]
    rw [mul_pow, h, one_mul]

variable {R S : Label → ℂ}

theorem directions (hz : IsPrimitiveRoot z 5) (law : RelationLaw R S)
    (hr : ∀ i, rowOf R i ≠ 0) (hw : ∀ i, rowOf S i ≠ 0) :
    Function.Injective (fun j : Dir × Bool => moving z (rowOf R) (rowOf S) j.1 j.2) ∧
    ∀ j : Dir × Bool, (moving z (rowOf R) (rowOf S) j.1 j.2)^10 ≠ 1 := by
  have h := to_slot hz.pow_eq_one (rowOf R) (rowOf S)
  constructor
  · rintro ⟨d,b⟩ ⟨e,c⟩ he
    change moving z (rowOf R) (rowOf S) d b = moving z (rowOf R) (rowOf S) e c at he
    have he' := congrArg (fun u : ℂ => u^10) he
    have hs := slot_inj law hr hw ((h d b).symm.trans (he'.trans (h e c)))
    have hd : d = e := slot_faithful hs
    subst e
    have hn : line (rowOf R) (rowOf S) d.1 d.2 ≠ 0 := reading_ne hr hw (slot d)
    have hk : moving z (rowOf R) (rowOf S) d true ≠ moving z (rowOf R) (rowOf S) d false := by
      intro heq
      apply param_sq hz d.1
      apply mul_right_cancel₀ hn
      rw [one_mul]
      exact heq
    cases b <;> cases c
    · rfl
    · exact (hk he.symm).elim
    · exact (hk he).elim
    · rfl
  · rintro ⟨d,b⟩ he
    have hs : slot d = .fixed := slot_inj law hr hw ((h d b).symm.trans
      (he.trans (one_pow 10).symm))
    change Slot.phase d.1.1 d.2 d.1.2 = Slot.fixed at hs
    cases hs

end BHP3Rect.Spectrum.Listed
