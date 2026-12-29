module

public import Cyc22TinyFrequency

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

/-- Three rows of eleven positions for the two-hit test. -/
abbrev Bank := Fin 3 × F

variable {L K : Type} [Field L] [Field K]

/-- Positive character sum on the same labelled sum-frequency mask. -/
@[expose] def value (w : L) (p : F → Bool) (t : F) : L :=
  ∑ j : F, if p j then power w (t*j) else 0

/-- Linear combination of the three character sums at the shifted frequencies. -/
@[expose] def moment (w : L) (p : F → Bool) (a b c : F) (C : Fin 3 → L) (l : F) : L :=
  value w p (a-l) * C 0 + value w p (b-l) * C 1 + value w p (c-l) * C 2

/-- The short-only key is a, the two repeated keys are b,c.
    H marks the common holes outside both time layers. -/
structure Equations (w : L) (p : F → Bool) (a b c : F) (C : Fin 3 → L) (H : F → Prop) : Prop where
  period : w^11 = 1
  live : w ≠ 1
  solo : C 0 ≠ 0
  mean : C 0 + C 1 + C 2 = 0
  odd : 11 * C 0 = 2 * moment w p a b c C a
  holes : ∀ l, H l → moment w p a b c C l = 0

/-- Coefficient of the selected row multiplied by a phase at its second index. -/
@[expose] def shifted (w : L) (C : Fin 3 → L) (i : Bank) : L := power w i.2 * C i.1

/-- Sum over selected keys of the three rows at the indicated affine offsets. -/
@[expose] def sample (p : F → Bool) (a b c : F) (Y : Bank → K) (l h : F) : K :=
  ∑ j : F, if p j then
    Y (0,h+(a-l)*j) + Y (1,h+(b-l)*j) + Y (2,h+(c-l)*j) else 0

variable {e : ℤ →+* L} {r : ℤ →+* K} {w : L} {p : F → Bool}
  {a b c : F} {C : Fin 3 → L} {H : F → Prop}

theorem sample_read (eq : Equations w p a b c C H)
    (T : Integral.Transfer e r (shifted w C)) (l h : F) :
    T.Reads (power w h * moment w p a b c C l) (sample p a b c T.Y l h) := by
  let row (j : F) : L := if p j then
    power w (h+(a-l)*j) * C 0 + power w (h+(b-l)*j) * C 1 +
      power w (h+(c-l)*j) * C 2 else 0
  have cast : power w h * moment w p a b c C l = ∑ j, row j := by
    unfold moment value
    simp only [Finset.sum_mul,mul_add,Finset.mul_sum]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases u : p j <;> simp [row,u,Orbit.plus w eq.period]; ring
  rw [cast]
  unfold sample
  refine T.total row _ fun j => ?_
  cases u : p j with
  | false => simpa [row,u] using T.origin
  | true =>
    simpa [row,u,shifted] using
      T.plus (T.plus (T.atom (0,h+(a-l)*j)) (T.atom (1,h+(b-l)*j)))
        (T.atom (2,h+(c-l)*j))

theorem eleven_read (P : Place K) (T : Integral.Transfer e r (shifted w C))
    {u : L} {v : K} (part : T.Reads u v) : T.Reads (11*u) v := by
  have pair := T.plus part part
  rw [P.cancel] at pair
  have four := T.plus pair pair
  have hit := T.plus part (T.plus (T.plus four four) pair)
  simpa only [add_zero,zero_add,show u + (((u+u+(u+u))+(u+u+(u+u)))+(u+u)) =
    11*u by ring] using hit

end Cyc22Tiny11.TwoHits
end
