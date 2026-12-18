module

public import ConductorDescent.SmallNorm.SevenPartitions
import ConductorDescent.Applications.SeparatedProducts
import ConductorDescent.Interval.ListCycles

/-!
# Mixed blocks at order twenty-four

The parity of a corrected list improves the crude cycle count from
seven to six. The directed rectangle from length eleven to length
thirteen needs more places than all twenty-three lags supply.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k p q : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem hit_count {I : Type*} (S : Finset I) (f : I → ℂ)
    (one : ∀ r : ℕ, r.Prime → ∀ a : ℂ, (S.filter fun x => f x ∈ cycleBag r a).card ≤ 1)
    (ho : Odd k) {X : Multiset ℂ} (cyc : Cycles k X) :
    ∃ c, k.minFac * c ≤ X.card ∧ c % 2 = X.card % 2 ∧ (S.filter fun x => f x ∈ X).card ≤ c := by
  classical
  induction cyc with
  | nil => exact ⟨0, by simp⟩
  | cons r a rp rd _ _ ih =>
    obtain ⟨c, lo, parity, cap⟩ := ih
    obtain ⟨i, hi⟩ := ho.of_dvd_nat rd
    have := Nat.minFac_le_of_dvd rp.two_le rd
    rw [Multiset.card_add, card_cycleBag]
    refine ⟨1 + c, by rw [Nat.mul_add, Nat.mul_one]; omega, by omega, ?_⟩
    simp only [Multiset.mem_add, filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (one r rp a) cap)

/-- A uniform even bound on the number of prime cycles at a lag bounds
all directed crossings between two disjoint full blocks. -/
theorem mixed_limit (ho : Odd k) (row : IsRow k A)
    (split : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    {d : ℕ} (even : Even d) (bound : 2 * (Fintype.card G + 1) < k.minFac * (d + 2))
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) {a b : ℂ}
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (blocks : cycleBag p a + cycleBag q b ≤ rowBag A) : p * q ≤ (Fintype.card G - 1) * d := by
  classical
  have nz (x : G) := letter_ne_zero ho.pos.ne' (row x)
  obtain ⟨S, T, dis, l, r, ns, nt⟩ := prime_blocks pp qp
    (letter_ne_zero ho.pos.ne' ha) (letter_ne_zero ho.pos.ne' hb) blocks
  let lag := fun z : G × G => z.1⁻¹ * z.2
  have at_lag (t : G) (ht : t ≠ 1) : ((S ×ˢ T).filter fun z => lag z = t).card ≤ d := by
    obtain ⟨c, size, parity, cap⟩ := hit_count _ (directedProduct A)
      (fun _ rp => one_crossing nz pp qp ne rp l r t) ho (split t ht)
    rw [Interval.corrected_length] at size parity
    have small : c < d + 2 := lt_of_mul_lt_mul_left (size.trans_lt bound) (Nat.zero_le _)
    obtain ⟨j, hj⟩ := even
    rw [filter_true_of_mem] at cap
    · exact cap.trans (by omega)
    rintro ⟨x, y⟩ h
    have e : x⁻¹ * y = t := (mem_filter.mp h).2
    subst t
    apply Multiset.mem_map.mpr
    refine ⟨Sum.inl (some x), mem_univ_val _, ?_⟩
    change A x * star (A (x * (x⁻¹ * y))) = A x * star (A y)
    rw [mul_inv_cancel_left]
  have total := sum_le_card_nsmul (univ.erase 1) _ d (fun t ht => at_lag t (mem_erase.mp ht).1)
  rw [sum_card_fiberwise_eq_card_filter _ _ lag, filter_true_of_mem, card_product, ns, nt,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at total
  · exact total
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy⟩ := mem_product.mp h
  exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis hx
    ((show x = y from inv_mul_eq_one.mp e).symm ▸ hy), mem_univ _⟩

/-- The remaining zero-row candidate at order twenty-four is a mixed
pair of blocks whose directed rectangle is too large. -/
theorem seven_at_24 (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G = 24)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  have first := (seven_partitions ho least (by omega) pair zero).1
  have n := card_rowBag A
  have h : Two k 11 13 (rowBag A) := by
    rcases first with h | h | h | h
    · omega
    · omega
    · exact h.2
    omega
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := h
  have split (t : G) (ne : t ≠ 1) := Interval.corrected_cycles ho least
    (.inr (.inr ⟨le_rfl, by omega⟩)) pair ne
  have := mixed_limit ho (A := A) pair.1 split (d := 6) ⟨3, rfl⟩
    (by rw [← least]; omega) (by decide : Nat.Prime 11) (by decide : Nat.Prime 13)
    (by decide) ha hb eq.ge
  omega

end ConductorDescent.SmallNorm
