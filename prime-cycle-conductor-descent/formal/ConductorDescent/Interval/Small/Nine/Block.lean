module

public import ConductorDescent.Interval.Small.Nine.Charge
public import ConductorDescent.Interval.Small.Nine.Masks

/-!
# The twenty-seven ordered pairs of sites in successive fibres
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c : List ℕ}
/-- The first three occurrence numbers read from the list are below nine. -/
@[expose]
def Within (a : List ℕ) := ∀ i : Fin 3, atSite a i.val < 9

/-- Sum the probe over all nine directed pairs from fibre a to fibre b. -/
@[expose]
def blockScore (f : ℕ → ℕ) (a b : List ℕ) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, entry probeWeight (f (atSite a i.val)) (f (atSite b j.val))

theorem expandThree (a : List ℕ) (f : ℕ → ℕ) :
    three a f = ∑ i : Fin 3, f (atSite a i.val) := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  rw [three, add_assoc]
  rfl

theorem expandEdge {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    (1 <<< (522*(8-i))) * (1 <<< (58*(8-j))) = edge i j := by
  rw [edge, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    one_mul, one_mul, one_mul, ← pow_add]
  congr 1
  omega

theorem Charge.blockScore (f : ℕ → ℕ) (ha : Within a) (hb : Within b) :
    Charge f (block a b) (NineSites.blockScore f a b) 9 := by
  rw [block, expandThree, expandThree, sum_mul, NineSites.blockScore]
  refine Charge.sum _ _ 3 fun i => ?_
  rw [mul_sum]
  refine Charge.sum _ _ 1 fun j => ?_
  rw [expandEdge (ha i) (hb j)]
  exact Charge.one f (ha i) (hb j)

/-- Total over successive fibres, with one correction for each of the three lifts. -/
@[expose]
def across (f : ℕ → ℕ) (a b c : List ℕ) : ℤ :=
  3 * probeWeight 0 + blockScore f a b + blockScore f b c + blockScore f c a

theorem quotient_read (f : ℕ → ℕ) (ha : Within a) (hb : Within b) (hc : Within c) :
    ((dot (matrix f) (mask a b c) + 3 * digit 0 : ℕ) : ℤ) - 30 * 1073741824 =
      across f a b c := by
  have h := (((Charge.blockScore f ha hb).add (Charge.blockScore f hb hc)).add
    (Charge.blockScore f hc ha)).read (by decide)
  rw [Nat.cast_add, mask, h, across, probeWeight]
  push_cast
  ring

end ConductorDescent.Interval.Small.NineSites
