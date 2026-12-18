module

public import ConductorDescent.Interval.NineteenPhases
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Applications.ProjectedEnergy

/-!
# One lag with an additional long cycle

Raise all terms to the long prime. The four pentagons vanish.
The remaining block and the sign have combined norm at most the
long prime plus one. The eighteen forced base cycles exceed this
energy, so an additional cycle is needed somewhere.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

omit [Group G] in
theorem Pentagons.project (j : Pentagons k B) (hk : k ≠ 0) (sp : s.Prime) (ne : s ≠ 5) :
    rowSum (fun x => B x ^ s) = -1 := by
  obtain ⟨D,size,sum,_⟩ := phase_list hk sp j.pack
  have zero : D = 0 := Multiset.card_eq_zero.mp (by simpa [Ne.symm ne] using size)
  rw [zero, Multiset.sum_zero, mul_zero, Assembly.completed, Multiset.map_cons,
    Multiset.sum_cons, one_pow, row_power] at sum
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact sum)

namespace Division

variable (P : Division k q s A)
include P

omit [Group G] in
theorem projected_norm :
    ‖rowSum (fun x => A x ^ s)‖ ≤ (s : ℝ) + 1 := by
  obtain ⟨X,adj,parts⟩ := P.form.form
  obtain ⟨qd,_,a,ha,b,hb,eq⟩ := parts
  have bound : ‖(X.map (· ^ s)).sum‖ = (s : ℝ) := by
    rw [eq, Multiset.map_add, Multiset.sum_add, off_block P.form.left qd ha
      ((Nat.coprime_primes P.form.right P.form.left).mpr P.ne.symm), zero_add,
      collapse P.form.right, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_eq_one_of_pow_eq_one hb P.hk, one_pow, mul_one]
  rw [← row_power]
  rcases adj with ⟨_,rfl⟩ | ⟨_,pos⟩
  · rw [Assembly.completed, Multiset.map_cons, Multiset.sum_cons, one_pow] at bound
    have top := norm_sub_le (1 + ((rowBag A).map (· ^ s)).sum) (1 : ℂ)
    rwa [add_sub_cancel_left, bound, norm_one] at top
  rw [pos, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    one_pow, add_comm (1 : ℂ)]
  exact (norm_add_le _ _).trans_eq (by rw [bound, norm_one])

theorem deficient (h : Pair k A B) (j : Pentagons k B) :
    ∃ t : G, t ≠ 1 ∧ ((rowBag (correctedList A B t)).map (· ^ s)).sum.re < (s : ℝ) := by
  by_contra! high
  have lo := sum_le_sum (s := univ.erase (1 : G)) fun t ht => high t (mem_erase.mp ht).1
  have types : s = 11 ∨ s = 13 := by have m := P.shape; unfold Mixed at m; omega
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, h.size, nsmul_eq_mul,
    ← Complex.re_sum, projected_identity h.odd.pos h.row h.swap.row, Complex.ofReal_re,
    j.project h.hk P.form.right (by omega), norm_neg, norm_one] at lo
  have hi := pow_le_pow_left₀ (norm_nonneg _) P.projected_norm 2
  rcases types with rfl | rfl <;> norm_num at lo hi <;> linarith

theorem extra (h : Pair k A B) (j : Pentagons k B) :
    ∃ t : G, t ≠ 1 ∧ ∃ L, Packing k (rowBag (correctedList A B t)) L ∧
      2 ≤ L.count s ∧ ∃ z ∈ roots k,
      z ^ s ≠ 1 ∧ cycleBag s z ≤ rowBag (correctedList A B t) := by
  obtain ⟨t,ne,small⟩ := P.deficient h j
  obtain ⟨L,pack⟩ := h.lag ne
  exact ⟨t,ne,L,pack,extra_phase h.hk P.form.right pack
    (P.long_mem h pack) (P.lower h pack) small⟩

end Division

end ConductorDescent.Interval.Nineteen
