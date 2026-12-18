module

public import ConductorDescent.Interval.Small.MovingRow
public import ConductorDescent.Interval.Small.MovingLag
import ConductorDescent.Interval.Small.OneDifference
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.AssemblyBags

/-!
# The number of changed labels is fixed away from the periods
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical Pointwise

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

variable [Group G]

variable {a b c d : ℂ} {t : G}

private theorem constant (qp : q.Prime) (qm : q ∣ m) {x : ℂ} (hx : x ∈ cycleBag q a) :
    x ^ m = a ^ m := by
  obtain ⟨w, rfl⟩ := qm
  rw [pow_mul, cycle_power qp hx, pow_mul]

private theorem unique (hk : 0 < k) (row : IsRow k B) (pp : p.Prime)
    (qp : q.Prime) (rp : r.Prime) (qm : q ∣ m) (rm : r ∣ m) (pm : p ∣ m)
    (am : a ^ m = 1) (bm : b ^ m = 1)
    (cp : (c ^ m) ^ p = 1) (dp : (d ^ m) ^ p = 1)
    (short : (powerImage m (rowBag B)).card < p)
    (eq : rowBag (correctedList A B t) =
      cycleBag q a + (cycleBag r b + (cycleBag p c + cycleBag p d)))
    (one : c ^ m = 1 ∨ d ^ m = 1) :
    powerCount m 1 (products t B) = Fintype.card G := by
  have allowed (x : ℂ) (h : x ∈ products t B) :
      x ^ m = 1 ∨ x ^ m = c ^ m ∨ x ^ m = d ^ m := by
    have mem : x ∈ rowBag (correctedList A B t) := by
      rw [Assembly.corrected]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr h)))
    rw [eq] at mem
    simp only [Multiset.mem_add] at mem
    rcases mem with h | h | h | h
    · exact .inl ((constant qp qm h).trans am)
    · exact .inl ((constant rp rm h).trans bm)
    · exact .inr (.inl (constant pp pm h))
    · exact .inr (.inr (constant pp pm h))
  rcases one with c1 | d1
  · apply one_difference hk row pp dp short
    intro x h
    rcases allowed x h with h | h | h
    · exact .inl h
    · exact .inl (h.trans c1)
    · exact .inr h
  apply one_difference hk row pp cp short
  intro x h
  rcases allowed x h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact .inl (h.trans d1)

private theorem middle (pp : p.Prime) (rp : r.Prime) (different : p ≠ r)
    (po : Odd p) (ro : Odd r)
    (bp : (b ^ m) ^ p = 1) (cp : (c ^ m) ^ p = 1) (dp : (d ^ m) ^ p = 1)
    (prod : (cycleBag r b + (cycleBag p c + cycleBag p d)).prod = 1) :
    b ^ m = 1 := by
  rw [Multiset.prod_add, Multiset.prod_add, odd_cycle_product ro, odd_cycle_product po,
    odd_cycle_product po] at prod
  have h := congrArg (· ^ m) prod
  simp only [mul_pow, one_pow, pow_right_comm c p, pow_right_comm d p,
    cp, dp, mul_one] at h
  rw [pow_right_comm] at h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_primes pp rp).mpr different) (orderOf_dvd_of_pow_eq_one bp)
    (orderOf_dvd_of_pow_eq_one h))

theorem changes (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (different : p ≠ r)
    (po : Odd p) (ro : Odd r) (qsize : q = Fintype.card G + 1) (size : q = r + 2 * p)
    (qm : q ∣ m) (rm : r ∣ m) (ap : ∀ x, A x ^ m = 1) (bp : ∀ x, (B x ^ m) ^ p = 1)
    (short : p ∣ m → (powerImage m (rowBag B)).card < p)
    (aq : a ^ q = 1)
    (eq : rowBag (correctedList A B t) = cycleBag q a + Y)
    (prod : Y.prod = 1) (shape : (∃ w, Y = cycleBag q w) ∨ Three k r p p Y) :
    powerCount m 1 (products t B) = Fintype.card G ∨
      powerCount m 1 (products t B) + moved p m = Fintype.card G := by
  have count := corrected_count m A B t
  have am : a ^ m = 1 := by
    obtain ⟨w, rfl⟩ := qm
    rw [pow_mul, aq, one_pow]
  rw [fixed hk pair.1 ap, eq, powerCount_add, count_full qp qm, ite_eq_left am] at count
  rcases shape with ⟨w, rfl⟩ | ⟨_, b, _, _, ⟨_, _, c, hc, d, hd, rfl⟩, rfl⟩
  · rw [count_full qp qm] at count
    split at count <;> omega
  have onY (x : ℂ) (hx : x ∈ cycleBag r b + (cycleBag p c + cycleBag p d)) :
      (x ^ m) ^ p = 1 := by
    apply corrected_powers (t := t) ap bp
    rw [eq]
    exact Multiset.mem_add.mpr (.inr hx)
  have bx := onY b (Multiset.mem_add.mpr (.inl (cycle_origin rp _)))
  have cx := onY c (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (cycle_origin pp _)))))
  have dx := onY d (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr (cycle_origin pp _)))))
  have bm := middle pp rp different po ro bx cx dx prod
  rw [powerCount_add, powerCount_add, count_full rp rm, ite_eq_left bm] at count
  unfold moved
  split
  · rename_i pm
    by_cases one : c ^ m = 1 ∨ d ^ m = 1
    · exact .inl (unique hk pair.2.1 pp qp rp qm rm pm am bm cx dx (short pm) eq one)
    rw [count_full pp pm, count_full pp pm, ite_eq_right (not_or.mp one).1,
      ite_eq_right (not_or.mp one).2] at count
    omega
  rename_i pm
  have cop := pp.coprime_iff_not_dvd.mpr pm
  rw [count_coprime hk hc pp cop, count_coprime hk hd pp cop, one_pow, cx, dx,
    ite_eq_left rfl] at count
  have := pp.pos
  omega


end SingleShift

end ConductorDescent.Interval.Small
