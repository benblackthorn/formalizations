module

public import Cyc22EraseFourSlices
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {w : MapKey} {p : LayerPair} {y z : Line} {c a b d : Key}

theorem short_labels (s : Slots p c a b d) (t : Key) (ht : t ∈ p.2) :
    t = c ∨ t = a ∨ t = b ∨ t = d := by
  simpa only [s.short, Finset.mem_insert, Finset.mem_singleton] using ht

theorem Slot.restrict_sum (h : Slot q w p y z) (s : Slots p c a b d) (g : Line) :
    (∑ i : F, z i * g i) = z (fld c)*g (fld c) + z (fld a)*g (fld a) +
      z (fld b)*g (fld b) + z (fld d)*g (fld d) := by
  have ca : fld c ≠ fld a := fun e => s.na ((show c = a from e) ▸ s.common)
  have cb : fld c ≠ fld b := fun e => s.nb ((show c = b from e) ▸ s.common)
  have cd : fld c ≠ fld d := fun e => s.nd ((show c = d from e) ▸ s.common)
  have ab : fld a ≠ fld b := s.ab
  have ad : fld a ≠ fld d := s.ad
  have bd : fld b ≠ fld d := s.bd
  let term (t : Key) (i : F) := if i = fld t then z (fld t) * g (fld t) else 0
  have piece (i : F) : z i * g i = term c i + term a i + term b i + term d i := by
    by_cases e : i = fld c
    · subst i
      simp [term,ca,cb,cd]
    by_cases f : i = fld a
    · subst i
      simp [term,e,ab,ad]
    by_cases u : i = fld b
    · subst i
      simp [term,e,f,bd]
    by_cases v : i = fld d
    · subst i
      simp [term,e,f,u]
    have out : (show Key from i) ∉ p.2 := by
      intro hit
      have eq : i = fld c ∨ i = fld a ∨ i = fld b ∨ i = fld d := short_labels s i hit
      exact eq.elim e (fun h₁ => h₁.elim f (fun h₂ => h₂.elim u v))
    have zero : z i = 0 := h.off i out
    simp [term,zero,e,f,u,v]
  rw [Finset.sum_congr rfl (fun i _ => piece i)]
  simp only [Finset.sum_add_distrib]
  simp [term]

theorem Slot.mass (h : Slot q w p y z) (s : Slots p c a b d) :
    z (fld c) + z (fld a) + z (fld b) + z (fld d) = 0 := by
  have sum := h.restrict_sum s (fun _ => 1)
  have zero := h.origin
  simp only [mul_one] at sum
  simp only [ft, zero_mul, wave_zero, mul_one] at zero
  exact sum.symm.trans zero

/-- Linear form in the selected values of the character line. -/
@[expose] def rowForm (c a b d i : Key) (z : Line) : ℂ :=
  Q i c*z (fld c) + Q i a*z (fld a) + Q i b*z (fld b) + Q i d*z (fld d)

theorem Slot.row_eq (h : Slot q w p y z) (hq : IsPrimitiveRoot q 22)
    (s : Slots p c a b d) (i : Key) (hi : i ∈ p.1) :
    tau q w * rowForm c a b d i z + gap q w y z * Sound.wave q w (-fld i) = 0 := by
  have e := h.equation hq (fld i)
  rw [h.missing i hi, mul_zero, h.restrict_sum s (fun j => X (j-fld i))] at e
  rw [e]
  unfold rowForm Q entry X
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
