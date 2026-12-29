module

public import RFT31T39WordLabels
public import RFT31MotionStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open NinthRoster NinthRoster.NinthFibre NinthRoster.LaurentImages T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

theorem phaseRatio (hξ : IsPrimitiveRoot ξ 9) (a b : Phase) :
    ξ^(a-b).val = ξ^a.val / ξ^b.val := by
  have he : ξ^((a-b)+b).val = ξ^(a-b).val * ξ^b.val := by
    rw [ZMod.val_add,CongruenceTorus.periodic hξ.pow_eq_one,pow_add]
  rw [sub_add_cancel] at he
  exact (eq_div_iff (pow_ne_zero _ (hξ.ne_zero (by decide)))).mpr he.symm

theorem phasePrimitive (hξ : IsPrimitiveRoot ξ 9) (hg : Valid g) :
    IsPrimitiveRoot (ξ ^ g.phase.val) 9 := by
  apply hξ.pow_of_coprime
  rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  exact hg.2

/-- Phase difference relative to the initial letter. -/
abbrev centered (w : Word) (j : Time) := w j - w 0

theorem actDiff (g : Move) (x : Pair) (b : Bool) (j : Time) :
    act g x b j - act g x b 0 = g.phase *
      (if g.reverse b then
        centered (x (toggle g.swap b)) (g.shift b) -
          centered (x (toggle g.swap b)) (g.shift b - g.time*j)
      else centered (x (toggle g.swap b)) (g.shift b + g.time*j) -
        centered (x (toggle g.swap b)) (g.shift b)) := by
  cases he : g.reverse b <;>
    simp [act,orient,he,centered,sub_eq_add_neg,add_comm] <;> ring

theorem moveRow (hξ : IsPrimitiveRoot ξ 9) (hg : Valid g)
    (x : Pair) (b : Bool) (r : Timeˣ) (hr : (r : Time) = g.time) :
    row (act g x b) ξ =
      sample r (g.shift b) (g.reverse b)
        (row (x (toggle g.swap b)) (ξ ^ g.phase.val)) := by
  funext j
  rw [row,actDiff,ZMod.val_mul,CongruenceTorus.periodic hξ.pow_eq_one,pow_mul,sample,hr]
  cases g.reverse b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    exact phaseRatio (phasePrimitive hξ hg) _ _

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
