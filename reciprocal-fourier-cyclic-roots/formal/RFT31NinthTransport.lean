module

public import RFT31NinthStatement
public import RFT31OrbitRecoding
import RFT31NineRotations
import RFT31NineCompose

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open BoundaryFibre CyclicFibre RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

/-- Time reversal and color negation must occur together. -/
theorem joint_reverse (w : Word) (hξ : IsPrimitiveRoot ξ 9) (s : Phase)
    (h : Time) (a : Bool) :
    autocorrelation w (ξ ^ (orient a s).val) (orient a h) =
      autocorrelation w (ξ ^ s.val) h := by
  cases a
  · rfl
  · symm
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
    intro j
    change (ξ ^ s.val) ^ (w (j + h) - w j).val =
      (ξ ^ (-s).val) ^ (w (j + h + -h) - w (j + h)).val
    rw [← rescale hξ.pow_eq_one, ← rescale hξ.pow_eq_one,
      add_neg_cancel_right, neg_mul, ← mul_neg, neg_sub]

theorem move_period (x : Pair) (b : Bool) (hξ : IsPrimitiveRoot ξ 9)
    (g : Move) (hg : Valid g) (h : Time) :
    autocorrelation (act g x b) ξ h =
      autocorrelation (x (toggle g.swap b)) (ξ ^ g.phase.val) (g.time * h) := by
  let a := g.reverse b
  let w := x (toggle g.swap b)
  have hu := orient_unit a hg.1
  change autocorrelation (recode w (orient a g.phase) (orient a g.time) (g.shift b)) ξ h = _
  rw [lag_recoding w hξ _ hu]
  have he : orient a g.time * h = orient a (g.time * h) := by
    cases a <;> simp [orient]
  rw [he, joint_reverse w hξ]

theorem transport (hx : validAtRoots x) (hxy : ReaderSame x y) : validAtRoots y := by
  obtain ⟨g, hg, rfl⟩ := (rotations x y).mp hxy
  intro ξ hξ h hh
  have hn : g.time * h ≠ 0 := by
    intro he
    exact hh (hg.1.mul_right_inj.mp (he.trans (mul_zero _).symm))
  have hs := hx _ (scaled_root hξ hg.2) _ hn
  rw [move_period x false hξ g hg, move_period x true hξ g hg]
  cases e : g.swap
  · exact hs
  · rw [add_comm]
    exact hs

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
