module

public import ConductorDescent.Interval.NinePositive

/-!
# The two overlaps total forty-two off the origin

On a cyclic group the three pairs of generators contribute
126 per choice of representatives. A value above 42 forces
another above 42 at the square. Three successive values
above 42 contradict the sum.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Finset

variable {H : Type v} [Group H] [Fintype H] {f g : H → ℕ}

private theorem squared (n : Fintype.card H = 9) {t : H} (ne : t ≠ 1) : t^2 ≠ 1 := by
  intro h
  have eq : t^9 = t := by rw [show 9 = 2*4+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul]
  exact ne (eq.symm.trans (ninth n t))

private theorem third_lag (n : Fintype.card H = 9) (s : Totals f g) {t : H} (ne : t^3 ≠ 1) :
    dot f (t^3) + dot g (t^3) = 42 :=
  s.cube ne (by rw [← pow_mul]; exact ninth n t)

private theorem three_pairs (n : Fintype.card H = 9) (s : Totals f g) {t : H} (ne : t^3 ≠ 1) :
    dot f t + dot g t + (dot f (t^2) + dot g (t^2)) +
      (dot f (t^4) + dot g (t^4)) = 126 := by
  let w := fun x => dot f x + dot g x
  have h := s.2 univ (mem_univ _) (fun _ _ => mem_univ _)
  rw [cycle n ne w,card_univ,n] at h
  have e : (∑ i : Fin 9, w (t^i.val)) =
      w 1 + (w t + (w (t^2) + (w (t^3) + (w (t^4) + (w (t^5) +
        (w (t^6) + (w (t^7) + w (t^8)))))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
    change w (t^0) + (w (t^1) + _) = _
    rw [pow_zero,pow_one]
    rfl
  have inv {i j : ℕ} (m : i+j = 9) : w (t^i) = w (t^j) := by
    unfold w
    rw [reverse n f t m,reverse n g t m]
  rw [e,inv (show 8+1 = 9 by decide),inv (show 7+2 = 9 by decide),
    inv (show 6+3 = 9 by decide),inv (show 5+4 = 9 by decide),pow_one] at h
  unfold w at h
  have := third_lag n s ne
  have := s.zero
  omega

private theorem propagate (n : Fintype.card H = 9) (s : Totals f g) {t : H}
    (ne : t ≠ 1) (high : 42 < dot f t + dot g t) :
    42 < dot f (t^2) + dot g (t^2) := by
  have nt : t^3 ≠ 1 := fun h => (s.cube ne h).not_gt high
  have := s.zero
  have := third_lag n s nt
  have := three_pairs n s nt
  have := positive_pair n f g t
  have := s.1 t
  omega

private theorem bound (n : Fintype.card H = 9) (s : Totals f g) {t : H} (ne : t ≠ 1) :
    dot f t + dot g t ≤ 42 := by
  by_contra! high
  have a := propagate n s ne high
  have b := propagate n s (squared n ne) a
  rw [← pow_mul,show 2*2 = 4 by decide] at b
  have nt : t^3 ≠ 1 := fun h => (s.cube ne h).not_gt high
  have := three_pairs n s nt
  omega

theorem Totals.off (s : Totals f g) (n : Fintype.card H = 9) {t : H} (ne : t ≠ 1) :
    dot f t + dot g t = 42 := by
  by_cases e : t^3 = 1
  · exact s.cube ne e
  have := bound n s ne
  have := bound n s (squared n ne)
  have t4 := bound n s (squared n (squared n ne))
  rw [← pow_mul,show 2*2 = 4 by decide] at t4
  have := three_pairs n s e
  omega

end ConductorDescent.Interval.Nine
