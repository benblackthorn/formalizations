module

public import ConductorDescent.Census24.OddProjection
public import ConductorDescent.Census24.OddProfile

/-!
# The histogram on the odd sites

Under the prescribed profile, each nonzero projected digit
picks three of the five completed slots. Their labels may repeat.
No odd site projects to zero.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

variable {q : ℕ}

/-- The histogram on sites of odd index. -/
@[expose]
def half (u : Word q) : Digit q → ℕ := columns 2 u 1

variable [NeZero q] {u : Word q} {xs : Slots q}

omit [NeZero q] in
theorem total (u : Word q) (d : Digit q) :
    columns 2 u 0 d + half u d = number u d := by
  have he : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [← sum_columns (m := 2), he, sum_pair (by decide)]
  rfl

theorem projection (hp : Profile (reduce q ∘ u)) (d : ZMod 5) :
    (∑ a, if reduce q a = d then half u a else 0) = if d = 0 then 0 else 3 := by
  rw [← hp d]
  simp only [half, columns, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i.val : ZMod 2) = 1
  · simp only [ite_eq_left hi, Function.comp_apply]
    have hh (a : Digit q) : (if reduce q a = d then if u i = a then 1 else 0 else 0 : ℕ) =
        if u i = a then if reduce q a = d then 1 else 0 else 0 := by split_ifs <;> rfl
    simp only [hh, Fintype.sum_ite_eq]
  simp only [ite_eq_right hi, ite_self, sum_const_zero]

theorem empty (hp : Profile (reduce q ∘ u)) {a : Digit q}
    (ha : reduce q a = 0) : half u a = 0 := by
  have hh := projection hp 0
  rw [ite_eq_left rfl, sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)] at hh
  simpa only [ite_eq_left ha] using hh a (mem_univ _)

theorem sum_labels (hq : q.Coprime 5) {M : Type} [AddCommMonoid M]
    (f : Digit q → M) (d : ZMod 5) :
    (∑ x, f (pairDigit hq d x)) = ∑ a, if reduce q a = d then f a else 0 := by
  let e := (ZMod.chineseRemainder hq.symm).symm.toEquiv
  have he (z : ZMod 5 × ZMod q) : reduce q (e z) = z.1 :=
    ((pairDigit_eq (d := z.1) (x := z.2) hq).mp rfl).1
  rw [← Equiv.sum_comp e (fun a => if reduce q a = d then f a else 0), Fintype.sum_prod_type]
  simp only [he, ← ite_sum_zero, Fintype.sum_ite_eq']
  rfl

theorem three (hq : q.Coprime 5) (hp : Profile (reduce q ∘ u))
    {d : ZMod 5} (hd : d ≠ 0) : ∑ x, half u (pairDigit hq d x) = 3 := by
  rw [sum_labels, projection hp, ite_eq_right hd]

theorem capacity (hq : q.Coprime 5) (hu : Complete u) (ha : Listed u xs)
    (d : ZMod 5) (x : ZMod q) : half u (pairDigit hq d x) ≤ (0::xs).count x := by
  rw [← inventory_at hq hu ha d x, fixed, ← total]
  omega

end Parity

end ConductorDescent.Census24.OddLabels
