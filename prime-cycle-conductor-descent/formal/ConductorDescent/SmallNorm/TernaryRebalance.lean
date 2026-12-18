module

public import ConductorDescent.Interval.TriangleLists
public import ConductorDescent.SmallNorm.TernaryUniform
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Test
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.ForcedCycle
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.Projection

/-!
# Recovering the original comparison in the twenty-first roots

Among twenty-four terms there can be zero or three seven-cycles.
In the latter case the two marks force one of the seven-cycles
to contain one, since just a single triangle remains. The three
seventh powers have product one. Thus they are a triangle or
three copies of one. The last case would add 21 to the sum of
the projected corrected lists, whose total is zero.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary ConductorDescent.Interval Interval.Triangles Finset

universe u

variable {X Y : Multiset ℂ} {p : ℕ}

private theorem primes21 (hp : p.Prime) (dv : p ∣ 21) : p = 3 ∨ p = 7 := by
  rw [show 21 = 3 * 7 from rfl, hp.dvd_mul] at dv
  simpa only [Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] using dv

/-- The second multiset records one seventh power from each seven-cycle. -/
private structure Track (X Y : Multiset ℂ) (n : ℕ) : Prop where
  size : X.card = 3 * n + 7 * Y.card
  marks : X.count 1 ≤ n + Y.count 1
  letters : AllLetters 3 Y
  product : X.prod ^ 7 = Y.prod
  power : (X.map (· ^ 7)).sum = 7 * Y.sum
  counts : ∀ u v : ℂ, u ^ 3 = v ^ 3 →
    X.count u + Y.count (v ^ 7) = X.count v + Y.count (u ^ 7)

private theorem track (h : Cycles 21 X) : ∃ n Y, Track X Y n := by
  induction h with
  | nil => exact ⟨0, 0, by constructor <;> simp [AllLetters]⟩
  | @cons r a rp rd ha T _ ih =>
    obtain ⟨n, Y, ht⟩ := ih
    have nz := letter_ne_zero (by decide : 21 ≠ 0) ha
    rcases primes21 rp rd with rfl | rfl
    · refine ⟨n + 1, Y, ?_⟩
      constructor
      · rw [Multiset.card_add, card_cycleBag, ht.size]
        omega
      · rw [Multiset.count_add, cycle_multiplicity rp nz]
        have := ht.marks
        split <;> omega
      · exact ht.letters
      · rw [Multiset.prod_add, mul_pow, odd_cycle_product (by decide : Odd 3),
          ← pow_mul, show a ^ (3 * 7) = 1 from ha, one_mul, ht.product]
      · rw [Multiset.map_add, Multiset.sum_add, off_block rp rd ha (by decide), zero_add,
          ht.power]
      intro u v eq
      rw [Multiset.count_add, Multiset.count_add, balanced_triangle nz u v eq,
        add_assoc, ht.counts _ _ eq, ← add_assoc]
    have cube : (a ^ 7) ^ 3 = 1 := by rw [← pow_mul]; exact ha
    refine ⟨n, a ^ 7 ::ₘ Y, ?_⟩
    constructor
    · rw [Multiset.card_add, card_cycleBag, Multiset.card_cons, ht.size]
      omega
    · rw [Multiset.count_add, cycle_multiplicity rp nz, Multiset.count_cons, one_pow]
      have := ht.marks
      simp only [eq_comm (a := (1 : ℂ))]
      split <;> omega
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | mem
      · exact cube
      exact ht.letters _ mem
    · rw [Multiset.prod_add, mul_pow, odd_cycle_product (by decide : Odd 7),
        Multiset.prod_cons, ht.product]
      have eq : (a ^ 7) ^ 7 = a ^ 7 := by
        calc
          _ = (a ^ 7) ^ (3 * 2 + 1) := rfl
          _ = _ := by rw [pow_succ, pow_mul, cube, one_pow, one_mul]
      rw [eq]
    · rw [Multiset.map_add, Multiset.sum_add, collapse rp, Multiset.sum_cons, ht.power]
      push_cast
      ring
    intro u v eq
    have := ht.counts _ _ eq
    simp only [Multiset.count_add, cycle_multiplicity rp nz, Multiset.count_cons]
    omega

private theorem triangle_or_one (h : AllLetters 3 Y) (m : 1 ∈ Y) (size : Y.card = 3)
    (prod : Y.prod = 1) : Y = cycleBag 3 1 ∨ Y.sum = 3 := by
  obtain ⟨Z, rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.card_cons] at size
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp (show Z.card = 2 by omega)
  have ha : a ^ 3 = 1 := h a (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, one_mul] at prod
  by_cases e : a = 1
  · subst a
    rw [one_mul] at prod
    right
    norm_num [prod]
  have hb : b = a ^ 2 := mul_left_cancel₀
    (letter_ne_zero (by decide : 3 ≠ 0) ha) (prod.trans ((pow_succ' a 2).symm.trans ha).symm)
  have hw : IsPrimitiveRoot a 3 := by
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ha e)
  left
  rw [cycle_generator hw, Eight.row_array, Fin.sum_univ_three]
  norm_num [hb]

private theorem alternatives (h : Cycles 21 X) (size : X.card = 24) (two : 2 ≤ X.count 1)
    (prod : X.prod = 1) :
    ((X.map (· ^ 7)).sum = 0 ∧ Balanced X) ∨ (X.map (· ^ 7)).sum = 21 := by
  obtain ⟨n, Y, fact⟩ := track h
  have len := fact.size
  have marks := fact.marks
  have yp := fact.product.symm
  rw [prod, one_pow] at yp
  have lift (b : Balanced Y) (zero : Y.sum = 0) : (X.map (· ^ 7)).sum = 0 ∧ Balanced X := by
    refine ⟨by rw [fact.power, zero, mul_zero], ?_⟩
    intro u v eq
    have e := fact.counts _ _ eq
    rw [b (v ^ 7) (u ^ 7) (by rw [pow_right_comm, pow_right_comm u, eq])] at e
    exact Nat.add_right_cancel e
  rcases (show Y.card = 0 ∨ Y.card = 3 by omega) with empty | three
  · have e := Multiset.card_eq_zero.mp empty
    exact .inl (lift (by simp [e, Balanced]) (by simp [e]))
  have mem : 1 ∈ Y := Multiset.count_pos.mp (by omega)
  rcases triangle_or_one fact.letters mem three yp with triangle | full
  · exact .inl (lift (triangle ▸ balanced_triangle one_ne_zero)
      (triangle ▸ cycle_sum (by decide : Nat.Prime 3) 1))
  right
  rw [fact.power, full]
  norm_num

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

private theorem pooled_count (A B : G → ℂ) (t : G) (z : ℂ) :
    (rowBag (correctedList A B t)).count z = Ten.Fibre.pooled A B t z := by
  rw [count_rowBag, occurrences, card_filter, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_option, Ten.Fibre.pooled, products, products, count_rowBag,
    count_rowBag, occurrences, occurrences, card_filter, card_filter]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
    Option.elim_some]
  rw [add_add_add_comm, ← add_assoc]
  by_cases one : (1 : ℂ) = z
  · subst z
    norm_num [-sum_boole]
    rfl
  simp [one, -sum_boole]
  rfl

theorem rebalance (size : Fintype.card G = 11) (pair : (A, B) ∈ legendrePairs k G)
    (a : IsRow 21 A) (b : IsRow 21 B)
    (sa : rowSum (fun i => A i ^ 7) = -1) (sb : rowSum (fun i => B i ^ 7) = -1) :
    Uniform A B := by
  classical
  let X (t : G) := rowBag (correctedList A B t)
  let f (t : G) := ((X t).map (· ^ 7)).sum
  have bound (t : G) (ne : t ≠ 1) : (f t = 0 ∧ Balanced (X t)) ∨ f t = 21 := by
    have row := corrected_row (P := (A, B)) a b t
    have cyc := cycles_of_two_primes (by decide : 0 < 21) (fun _ => primes21)
      (letters_rowBag _ row) (corrected_zero pair ne)
    have two : 2 ≤ (X t).count 1 := by
      unfold X
      rw [pooled_count, Ten.Fibre.pooled, ite_eq_left rfl]
      omega
    exact alternatives cyc (by rw [corrected_length, size]) two (lag_product (by decide) a b t)
  have sum : ∑ t ∈ univ.erase 1, (f t).re = 0 := by
    rw [← Complex.re_sum]
    unfold f X
    rw [projected_identity (by decide : 0 < 21) a b, sa, sb]
    norm_num
  have nn (t : G) (ht : t ∈ univ.erase 1) : 0 ≤ (f t).re := by
    rcases bound t (mem_erase.mp ht).1 with h | h
    · rw [h.1]; simp
    rw [h]; norm_num
  intro t ne u v eq q _
  rcases bound t ne with ⟨_, balanced⟩ | high
  · simp only [← pooled_count]
    rw [balanced _ _ eq, balanced (q * v) (q * u) (by rw [mul_pow, mul_pow, eq])]
  have n := (sum_eq_zero_iff_of_nonneg nn).mp sum t (mem_erase.mpr ⟨ne, mem_univ _⟩)
  rw [high] at n
  norm_num at n

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
