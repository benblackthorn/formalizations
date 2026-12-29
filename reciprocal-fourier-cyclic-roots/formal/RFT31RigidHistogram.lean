module

public import RFT31RigidStatement
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

/-- Multiplicity two at phase zero and three at every other phase. -/
abbrev uniform (d : Phase) : ℤ := if d = 0 then 2 else 3

/-- Alternating sign on the time indices. -/
abbrev parity (j : Time) : ℤ := if j.val % 2 = 0 then 1 else -1

/-- Word of phase differences at the given cyclic lag. -/
abbrev difference (w : Word) (h : Time) : Word := fun i => w (i + h) - w i

/-- Sum of the first n terms by recursion on the length. -/
noncomputable abbrev accumulate {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) : A :=
  Nat.rec (motive := fun _ => A) 0 (fun j acc => acc + f j) n

theorem accumulate_eq {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    accumulate f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => exact (Finset.sum_range_zero f).symm
  | succ n ih =>
    change accumulate f n + f n = _
    rw [ih, Finset.sum_range_succ]

theorem on_times (f : Time → ℤ) :
    accumulate (fun j => f j) 26 = ∑ i : Time, f i := by
  rw [accumulate_eq, Finset.sum_range]
  refine Fintype.sum_equiv (ZMod.finEquiv 26).toEquiv _ _ ?_
  intro i
  exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 26) i))

theorem on_colors (f : Phase → ℂ) :
    ∑ d : Phase, f d = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have eq : accumulate (fun i => f i) 9 = ∑ d : Phase, f d := by
    rw [accumulate_eq, Finset.sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv 9).toEquiv _ _ ?_
    intro i
    exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 9) i))
  rw [← eq]
  change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 = _
  rw [zero_add]

/-- Sum of the weights at positions with the specified phase. -/
noncomputable abbrev bins (w : Word) (f : Time → ℤ) (d : Phase) : ℤ :=
  accumulate (fun j => if w j = d then f j else 0) 26

theorem by_color (w : Word) (f : Time → ℤ) (ξ : ℂ) :
    (∑ j : Time, (f j : ℂ) * ξ ^ (w j).val) =
      ∑ d : Phase, (bins w f d : ℂ) * ξ ^ d.val := by
  have hb (d : Phase) : bins w f d = ∑ j : Time, if w j = d then f j else 0 :=
    on_times (fun j => if w j = d then f j else 0)
  have hs (g : Time → ℤ) : ((∑ j, g j : ℤ) : ℂ) = ∑ j, (g j : ℂ) :=
    map_sum (Int.castRingHom ℂ) g Finset.univ
  have hx (a d : Phase) (r : ℤ) :
      ((if a = d then r else 0 : ℤ) : ℂ) = if a = d then (r : ℂ) else 0 := by
    split <;> simp
  simp only [hb, hs, hx, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem plain (w : Word) (ξ : ℂ) :
    (∑ j : Time, ξ ^ (w j).val) =
      ∑ d : Phase, (bins w (fun _ => 1) d : ℂ) * ξ ^ d.val := by
  simpa using by_color w (fun _ => 1) ξ

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
