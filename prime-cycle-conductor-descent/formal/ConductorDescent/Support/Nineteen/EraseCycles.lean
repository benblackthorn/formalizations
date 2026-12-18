module

public import ConductorDescent.Statements.NineteenProfiles
import ConductorDescent.Support.Nineteen.SingleNineteen
public import ConductorDescent.Interval.NineteenForty
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.Normalization
import ConductorDescent.Support.Deletion
import ConductorDescent.Interval.Weights

/-!
# Pentagon splittings and phase sums after deletion
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)

variable {k q : ℕ} {A B : Row} {R : Lags}

theorem pentagon_sum {ι : Type} [Fintype ι] {h : ℕ} {W : ι → ℂ}
    (split : SplitsIntoCycles h 5 W) : rowSum W = 0 := by
  let : Fintype ↥(roots 5) :=
    (Set.finite_of_encard_eq_coe (Interval.encard_roots (by decide : 0 < 5))).fintype
  obtain ⟨a,_,e,eq⟩ := split
  rw [rowSum,← e.sum_comp W,Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun i _ => by
    simp only [eq,← Finset.mul_sum,Interval.roots_sum (by decide : 1 < 5),mul_zero]

theorem J.sum (a : J A) : rowSum A = -1 := by
  have h := pentagon_sum a
  rw [rowSum,Fintype.sum_option] at h
  exact eq_neg_of_add_eq_zero_right h

theorem delete_one (k q : ℕ) : deletePrimary k q 1 = 1 := by
  simp [deletePrimary,primaryProjection]

theorem delete_pow (k q : ℕ) (z : ℂ) (n : ℕ) :
    deletePrimary k q (z ^ n) = (deletePrimary k q z) ^ n := by
  induction n with
  | zero => simp only [pow_zero,delete_one]
  | succ n ih => rw [pow_succ,delete_mul,ih,pow_succ]

theorem delete_pentagons {ι : Type} {h : ℕ} {W : ι → ℂ}
    (hk : 0 < k) (d : 5 ∣ k) (qp : q.Prime) (ne : 5 ≠ q)
    (split : SplitsIntoCycles h 5 W) : SplitsIntoCycles h 5 (deletePrimary k q ∘ W) := by
  obtain ⟨c,unit,e,eq⟩ := split
  refine ⟨deletePrimary k q ∘ c,fun i => ?_,e,fun i z => ?_⟩
  · simp [deletePrimary,primaryProjection,norm_pow,unit]
  have fix : deletePrimary k q z.val = z.val := by
    by_cases hq : q ∣ k
    · exact keep_other_prime hk qp hq Nat.prime_five d ne z.property
    exact absent_deletion hq (letter_of_dvd d z.property)
  simp only [Function.comp_apply,eq,delete_mul,fix]

theorem J.deleted (a : J A) (hk : 0 < k) (d : 5 ∣ k) (qp : q.Prime) (ne : 5 ≠ q) :
    J (deletePrimary k q ∘ A) := by
  have eq : completedRow (deletePrimary k q ∘ A) =
      deletePrimary k q ∘ completedRow A := by
    funext i
    cases i
    · exact (delete_one k q).symm
    rfl
  rw [J,eq]
  exact delete_pentagons hk d qp ne a

theorem InverseLags.ne (lags : InverseLags k A B R) {t : Time} (n : 0 < number q (R t)) :
    t ≠ 1 := by
  rintro rfl
  simp [lags.1,number] at n

theorem InverseLags.divides (lags : InverseLags k A B R) {t : Time}
    (n : 0 < number q (R t)) : q ∣ k := by
  have h := lags.2.1 t (lags.ne n)
  exact (h.packing.part (List.count_pos_iff.mp n)).2.1

theorem phases_eq (pair : Pair k A B) (lags : InverseLags k A B R)
    (qp : q.Prime) (hq : q ∣ k) :
    ((‖rowSum (deletePrimary k q ∘ A)‖ ^ 2 +
      ‖rowSum (deletePrimary k q ∘ B)‖ ^ 2 : ℝ) : ℂ) = 2 + q * phaseTotal k q R id := by
  have hk := Nat.le_of_dvd pair.odd.pos hq
  have h := (deletion_energy Time k q (qp.one_lt.trans_le hk) pair.odd qp hq A B
    pair.row pair.swap.row R lags.2.1).2.1
  refine h.trans ?_
  have eq : phaseTotal k q R id = ∑ t, (imagesAt k q (R t)).sum := by
    simp [phaseTotal,imagesAt]
  rw [eq,← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Time))]
  simp [lags.1,imagesAt]

theorem zero_phases (pair : Pair k A B) (lags : InverseLags k A B R)
    (a : J (deletePrimary k q ∘ A)) (b : J (deletePrimary k q ∘ B)) (qp : q.Prime) :
    phaseTotal k q R id = 0 := by
  by_cases hq : q ∣ k
  · have e := phases_eq pair lags qp hq
    rw [a.sum,b.sum] at e
    have nz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qp.ne_zero
    have simple : (2 : ℂ) = 2 + q * phaseTotal k q R id := by
      simpa only [norm_neg,norm_one,one_pow,one_add_one_eq_two,Complex.ofReal_ofNat] using e
    apply (mul_eq_zero.mp (show (q : ℂ) * phaseTotal k q R id = 0 from ?_)).resolve_left nz
    exact add_left_cancel (simple.symm.trans (add_zero (2 : ℂ)).symm)
  apply Finset.sum_eq_zero
  intro t _
  have nil : ((R t).filter fun c => c.1 == q) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc eq
    have h : q ∈ (R t).map Prod.fst := List.mem_map.mpr ⟨c,hc,beq_iff_eq.mp eq⟩
    exact hq (lags.divides (List.count_pos_iff.mpr h))
  simp only [nil,List.map_nil,List.sum_nil]

end Order19

end ConductorDescent.Statements
