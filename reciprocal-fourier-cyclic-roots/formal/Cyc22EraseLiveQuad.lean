module

public import Cyc22EraseLiveContact

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

private theorem table : ∀ j : Fin 13, (∑ x : Key, x^j.val) =
    (if j.val = 10 then -1 else 0) := by decide

theorem power_sum (j : ℕ) (lt : j < 13) :
    (∑ x : Key, x^j) = (if j = 10 then -1 else 0) := table ⟨j,lt⟩

theorem square_sum (a b c : Key) (j : ℕ) (lt : j < 11) :
    mu (fun x => a*x^2+b*x+c) j =
      a * (if j+2 = 10 then -1 else 0) + b * (if j+1 = 10 then -1 else 0) +
      c * (if j = 10 then -1 else 0) := by
  rw [← power_sum (j+2) (Nat.add_lt_add_right lt 2),
    ← power_sum (j+1) (Nat.lt_succ_of_lt (Nat.succ_lt_succ lt)),
    ← power_sum j (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt lt))]
  rw [mu,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [pow_add x j 2,pow_succ x j]
  ring

theorem low_square {t : Key → Key} (low : Low 4 t) (drop : mu t 7 = 0) (empty : t 0 = 0) :
    ∃ a b : Key, ∀ x, t x = a*x^2+b*x := by
  let a := -mu t 8
  let b := -mu t 9
  let c := -mu t 10
  let v := fun x => a*x^2+b*x+c
  have equal (j : ℕ) (lt : j < 11) : mu t j = mu v j := by
    dsimp only [v]
    rw [square_sum a b c j lt]
    have cases11 : ∀ i : Fin 11, i.val < 7 ∨ i.val = 7 ∨ i.val = 8 ∨
        i.val = 9 ∨ i.val = 10 := by decide
    rcases (show j < 7 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 from cases11 ⟨j,lt⟩) with
      small | rfl | rfl | rfl | rfl
    · have bound : j+2 < 10 := Nat.lt_succ_of_lt (Nat.add_lt_add_right small 2)
      rw [low j (Nat.add_lt_add_right small 4),ite_eq_right bound.ne,
        ite_eq_right ((Nat.lt_succ_self (j+1)).trans bound).ne,
        ite_eq_right (small.trans (by decide : (7:ℕ) < 10)).ne]
      ring
    · simp [drop]
    · simp [a]
    · simp [b]
    · simp [c]
  have diffzero : ∀ x, t x - v x = 0 := by
    apply zero_moments 11 Finset.univ (fun x => t x - v x)
      (by decide) (fun x off => (off (Finset.mem_univ x)).elim)
    intro j lt
    have h := equal j lt
    simp only [mu,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have cz := sub_eq_zero.mp (diffzero 0)
  have zero : c = 0 := by simpa [v,empty] using cz.symm
  refine ⟨a,b,?_⟩
  intro x
  simpa only [v,zero,add_zero] using sub_eq_zero.mp (diffzero x)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
