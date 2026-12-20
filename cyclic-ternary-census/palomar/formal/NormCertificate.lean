module

public import NativeCorrelation
public import CensusDefinitions

public section

namespace TernaryMate

/-- An encoded word and the two Eisenstein coordinates of its character. -/
structure Certificate where
  /-- The base-three encoding of the word. -/
  digits : ℕ
  /-- The coordinate of one in the character value. -/
  realPart : ℕ
  /-- The coordinate of the cube root in the character value. -/
  omegaPart : ℕ

/-- The character value at the generator, in the basis 1 and a cube root. -/
@[expose] def frequency (p : ℕ) (c : Certificate) : Eis (ZMod (p*p)) :=
  ⟨c.realPart, c.omegaPart⟩

/-- All hypotheses on the character and the residual are finite tests. -/
@[expose] def Certificate.check (n p : ℕ) [NeZero n] (c : Certificate) : Bool :=
  let z := frequency p c
  let r : ZMod (p*p) := 2*(n+1) - (eval (Census.digits (n := n) c.digits) (fun j => z^j.val)).norm
  decide (z^n=1 ∧ z*star z=1 ∧ (∑ j : ZMod n, z^j.val)=0 ∧
    r.val%p=0 ∧ r≠0)

theorem Certificate.sound {n p : ℕ} [NeZero n] [NeZero (p*p)] [Fact p.Prime] (hp : p%3=2)
    {c : Certificate} (h : c.check n p = true) :
    ¬ ∃ b, ∀ s : ZMod n, s ≠ 0 →
      Census.lag (Census.digits c.digits) s + Census.lag b s = -2 := by
  change decide _ = true at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := of_decide_eq_true h
  rintro ⟨b,hb⟩
  apply cyclic_no_mate hp _ (frequency p c) h1 h2 h3 ?_ h5 ⟨b,(native_iff _ _).mpr hb⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h4)

end TernaryMate
