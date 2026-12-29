module

public import Cyc22EraseFourLedger
public import Mathlib.Algebra.Field.ZMod

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

theorem key_ne {x y : Key} (h : x ≠ y) : (x.val:F) ≠ (y.val:F) :=
  (by decide : ∀ i j : Key, i ≠ j → (i.val:F) ≠ (j.val:F)) x y h

theorem determinant_ne {p : LayerPair} {c a b d : Key} (t : Slots p c a b d) :
    (labels a b d c).vand ≠ 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ca : c ≠ a := fun e => t.na (e ▸ t.common)
  have cb : c ≠ b := fun e => t.nb (e ▸ t.common)
  have cd : c ≠ d := fun e => t.nd (e ▸ t.common)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (key_ne t.ab.symm)) (sub_ne_zero.mpr (key_ne t.ad.symm)))
      (sub_ne_zero.mpr (key_ne ca))) (sub_ne_zero.mpr (key_ne t.bd.symm)))
      (sub_ne_zero.mpr (key_ne cb))) (sub_ne_zero.mpr (key_ne cd))

/-- No local ordinate has been changed by a multiplier so far. -/
structure Forced (p : Ticket) (h i : Points F) : Prop where
  mass : p.mass = 0
  step : p.shift ≠ 0 → h.sum = i.sum ∧ quad p h i = 0 ∧ cube p h i = 0

theorem Pencil.force {d : Digit F} {p : Ticket} {h i : Points F}
    (a : Pencil d p h i) (hn : h.vand ≠ 0) (in' : i.vand ≠ 0)
    (drop : void d) : Forced p h i := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have z : leader h i ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (by decide : density F ≠ 0)) hn) in'
  obtain ⟨dk,dl,dm,dn⟩ := drop
  have m := (mul_eq_zero.mp (a.zero.symm.trans dk)).resolve_left z
  refine ⟨m, ?_⟩
  intro nz
  have f := a.one
  rw [dl,mul_zero,linear,m,mul_zero,zero_add] at f
  have ne : (30:F) ≠ 0 := by decide
  have eq : h.sum = i.sum := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp f.symm).resolve_left z)).resolve_left ne)).resolve_right nz)
  have g := a.two eq
  rw [dm,mul_zero,m,mul_zero,zero_add] at g
  have g' : quad p h i = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left z)).resolve_left (by decide)
  have j := a.three eq
  rw [dn,mul_zero,m,mul_zero,zero_add,g',mul_zero,zero_add] at j
  have j' : cube p h i = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp j.symm).resolve_left z)).resolve_left (by decide)
  exact ⟨eq,g',j'⟩

theorem forced {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {w : MapKey} {M : Finset Key} {p : LayerPair} {c a b d v j l r s t u : Key}
    (board : Board q w M p c a b d v j l) (selection : Slice M r s t u) :
    Forced (tally r s t u) (labels v j l c) (labels a b d c) :=
  (ledger v j l a b d c r s t u).force (determinant_ne board.rows)
    (determinant_ne board.cols) (necessary hq board selection)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
