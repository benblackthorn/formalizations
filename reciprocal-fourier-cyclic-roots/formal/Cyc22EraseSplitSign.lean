module

public import Cyc22EraseSplitShape

public section

/- Opposite input bits give a signed kernel. If eleven outputs
   meet both bits its augmentation at one cannot vanish mod 11. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
open scoped BigOperators Classical
open Polynomial

variable {q : ℂ}

/-- Monomial for a reflected position and a forward position at a shared frequency. -/
@[expose] def term (i l j : Key) : ℤ[X] :=
  X ^ ((reverseKey l).val * j.val + j.val * i.val)

/-- Difference of the two layer sums of reflected-forward monomials. -/
@[expose] def signed (W : Finset G) (i l : Key) : ℤ[X] :=
  (∑ j ∈ layer W false, term i l j) - ∑ j ∈ layer W true, term i l j

theorem not_equal (a b : ℕ) (tot : a + b = 11) (ha : 0 < a) (hb : 0 < b) :
    (a : ZMod 11) - (b : ZMod 11) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro eqn
  let s : Key := ⟨a,by linarith only [tot,hb]⟩
  let t : Key := ⟨b,by linarith only [tot,ha]⟩
  have e : s = t := (Lowering.cast_key s).symm.trans (eqn.trans (Lowering.cast_key t))
  have e' : a = b := congrArg Fin.val e
  have impossible : ∀ i : Fin 11, i.val + i.val ≠ 11 := by decide
  exact impossible s (by change a + a = 11; rw [← e'] at tot; exact tot)

theorem signed_nonzero (hq : IsPrimitiveRoot q 22) (W : Finset G) (i l : Key)
    (cw : W.card = 11) (mix : ∀ d : Bool, 0 < (layer W d).card) :
    aeval (q^12) (signed W i l) ≠ 0 := by
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  intro bad
  have law : aeval (1 : ZMod 11) (signed W i l) = 0 :=
    Cyc22.Prime11.at_one hw _ bad
  apply not_equal _ _ ((split_card W).symm.trans cw) (mix false) (mix true)
  simpa [signed,term] using law

theorem transfer (hq : IsPrimitiveRoot q 22) (b d : Bool) (i l j : Key) :
    phase q (-(tag (!b) l)) (tag d j) * phase q (tag d j) (tag b i) =
      (if d then -1 else 1) * aeval (q^12) (term i l j) := by
  rw [reverse_tag,tag_phase hq,tag_phase hq]
  cases b <;> cases d <;> simp [term,digit,pow_add,pow_mul]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Disjoint
end
