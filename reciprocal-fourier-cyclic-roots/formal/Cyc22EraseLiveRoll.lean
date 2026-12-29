module

public import Cyc22EraseLiveThree

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical

/-- Integer coefficient array on the eleven keys. -/
abbrev Roll := Key → ℤ

variable {K : Type} [CommRing K]

/-- Evaluation of a coefficient array against a function into a ring. -/
@[expose] def value (u : Key → K) (p : Roll) : K := ∑ k, (p k : K) * u k

/-- Cyclic convolution of two integer coefficient arrays. -/
@[expose] def spin (p s : Roll) : Roll := fun k => ∑ t, p t*s (k-t)

/-- Unit coefficient at the specified key and zero elsewhere. -/
@[expose] def singleton (t : Key) : Roll := fun k => if t = k then 1 else 0

theorem read_single (u : Key → K) (t : Key) : value u (singleton t) = u t := by
  rw [value,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · simp [singleton]
  · intro k _ ne
    simp [singleton,ne.symm]

theorem read_diff (u : Key → K) (p s : Roll) :
    value u (p - s) = value u p - value u s := by
  simp only [value,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem read_add (u : Key → K) (p s : Roll) :
    value u (p+s) = value u p + value u s := by
  simp only [value,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem read_spin {u : Key → K} (hu : ∀ x y, u (x+y) = u x*u y) (p s : Roll) :
    value u (spin p s) = value u p * value u s := by
  simp only [value,spin,Int.cast_sum,Int.cast_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_bij (fun k _ => k-x) (fun _ _ => Finset.mem_univ _)
    (fun (a : Key) _ (b : Key) _ eq => by
      simpa only [sub_add_cancel] using congrArg (fun t : Key => t + x) eq) ?_ ?_
  · intro y _
    exact ⟨y+x,Finset.mem_univ _,add_sub_cancel_right _ _⟩
  · intro k _
    have e : u k = u x * u (k-x) := by rw [← hu,add_comm x (k-x),sub_add_cancel]
    rw [e]
    ring

/-- Integer coefficients of the affine sum with diagonal correction. -/
@[expose] def book (M : Finset Key) (y i : Key) : Roll := fun k =>
  2 * LiveTwo.tick M (fun x => (1-x)*y+x*i) k -
    (if y = i then 11 * singleton y k else 0)

theorem read_book (u : Key → K) (M : Finset Key) (y i : Key) :
    value u (book M y i) = cost u M y i := by
  have tick := LiveTwo.tick_value M (fun x => (1-x)*y+x*i) u
  have sign : (∑ t, (singleton y t : K) * u t) = u y := read_single u y
  by_cases eq : y = i
  · simp only [value,book,cost,ite_eq_left eq,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      sub_mul (2 * _ : K),Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,tick,sign]
  · simp only [value,book,cost,ite_eq_right eq,sub_zero,Int.cast_mul,Int.cast_ofNat,
      mul_assoc,← Finset.mul_sum,tick]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
