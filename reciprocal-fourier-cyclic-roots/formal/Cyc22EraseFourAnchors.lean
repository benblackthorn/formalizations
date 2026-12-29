module

public import Cyc22EraseFourExclusive

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

variable {q : ℂ} {w : MapKey} {p : LayerPair} {M : Finset Key} {y z : Line}
  {c a b d v j l : Key}

/-- Difference first against the exclusive row v and then exclusive column a. -/
@[expose] def edge (q : ℂ) (w : MapKey) (M : Finset Key) (v a h i : Key) : ℂ :=
  (phase q w M h i - phase q w M v i) - (phase q w M h a - phase q w M v a)

/-- Contraction of three Schur edge entries with the indicated line values. -/
@[expose] def act (q : ℂ) (w : MapKey) (M : Finset Key) (v a b d c h : Key) (z : Line) : ℂ :=
  edge q w M v a h b * z (fld b) + edge q w M v a h d * z (fld d) +
    edge q w M v a h c * z (fld c)

theorem extras (t : Slots p.swap c v j l) :
    v ∈ p.1 ∧ j ∈ p.1 ∧ l ∈ p.1 := by
  change v ∈ p.swap.2 ∧ j ∈ p.swap.2 ∧ l ∈ p.swap.2
  rw [t.short]
  simp

theorem Signal.anchor (s : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (i : Slots p c a b d) (t : Slots p.swap c v j l)
    (h : Key) (hh : h ∈ p.1) :
    2 * act q w M v a b d c h z = 11 * Sound.wave q w (fld h) * z (fld h) := by
  have e := s.row hq h hh
  have f := s.row hq v (extras t).1
  rw [s.on_four i, s.mass i] at e
  rw [s.on_four i, s.mass i, s.off v t.na, mul_zero] at f
  calc
    _ = (2 * (z (fld c)*phase q w M h c +
          (-(z (fld c)+z (fld b)+z (fld d))*phase q w M h a +
            (z (fld b)*phase q w M h b + z (fld d)*phase q w M h d))) + hole q w y z) -
        (2 * (z (fld c)*phase q w M v c +
          (-(z (fld c)+z (fld b)+z (fld d))*phase q w M v a +
            (z (fld b)*phase q w M v b + z (fld d)*phase q w M v d))) + hole q w y z) := by
      unfold act edge
      ring
    _ = _ := by rw [e,f,sub_zero]

theorem Signal.anchored (s : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (i : Slots p c a b d) (t : Slots p.swap c v j l) :
    act q w M v a b d c j z = 0 ∧ act q w M v a b d c l z = 0 ∧
    2 * act q w M v a b d c c z = 11 * Sound.wave q w (fld c) * z (fld c) := by
  refine ⟨?_,?_,s.anchor hq i t c i.common⟩
  · have e := s.anchor hq i t j (extras t).2.1
    rw [s.off j t.nb, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero
  · have e := s.anchor hq i t l (extras t).2.2
    rw [s.off l t.nd, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left two_ne_zero

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
