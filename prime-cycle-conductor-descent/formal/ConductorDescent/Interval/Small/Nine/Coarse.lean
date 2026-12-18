module

public import ConductorDescent.Interval.Small.Nine.Offsets

/-!
# The quotient score is the sum over the three lifts
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {e : Fin 3 × Fin 3 ≃ Fin 9} (l : Layout e) {m : Fin 3} (hm : m.val < 2)
  {n : ℕ} (hn : n < 887)
theorem sum3 (f : Fin 3 → ℤ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero, add_assoc]
  rfl

namespace Layout

theorem single (i : Fin 3) (j : ℕ) :
    (l.draw m hm n hn).ordered (loc l.b i.val j) =
      word n (atSite (l.v i) (signedIndex (flip l.b i) (Fin.ofNat 3 j)).val) := by
  rw [orient_val]
  exact congrArg (word n) (l.index i _)

theorem between (i : Fin 3) :
    blockScore (word n) (l.v i) (l.v (i+1)) =
      ∑ j : Fin 3, ∑ w : Fin 3,
        acrossAt (l.draw m hm n hn).ordered l.b m.val l.jump.val w.val i.val j.val := by
  symm
  unfold blockScore
  refine Fintype.sum_equiv (orientEquiv (flip l.b i)) _ _ fun j => ?_
  let u := Fin.ofNat 3 (j.val + coordinate m.val l.jump.val i.val)
  let f := (Equiv.addLeft u).trans (orientEquiv (flip l.b (i+1)))
  refine Fintype.sum_equiv f _ _ fun w => ?_
  have low : (i.val + 1) % 3 = (i+1).val := rfl
  rw [acrossAt, low, l.single hm hn, l.single hm hn, Fin.ofNat_val_eq_self,
    ← Fin.ofNat_add]
  rfl

theorem lifts :
    (l.draw m hm n hn).coarse =
      ∑ w : Fin 3, external (l.draw m hm n hn).ordered l.b m.val l.jump.val w.val := by
  simp only [Drawing.coarse, across, external, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  conv_rhs =>
    arg 2
    rw [sum_comm]
    enter [2, i]
    rw [sum_comm, ← between]
  simp only [sum3, draw]
  change 3 * probeWeight 0 + blockScore _ (l.v 0) (l.v 1) + blockScore _ (l.v 1) (l.v 2)
    + blockScore _ (l.v 2) (l.v 0) = _
  push_cast
  simp only [add_assoc]

end Layout

end ConductorDescent.Interval.Small.NineSites
