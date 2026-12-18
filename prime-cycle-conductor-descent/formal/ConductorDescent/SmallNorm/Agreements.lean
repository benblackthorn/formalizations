module

public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.Interval.ListCycles

/-!
# Agreement totals in one prime subgroup

Count ordered pairs of sites having the same qth power. Every full
q-block contributes its size squared. Summing over right lags gives
the same total, including the diagonal exactly once.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q : ℕ} {G : Type u} [Fintype G]

/-- Ordered pairs of occurrences with equal qth powers. -/
@[expose]
noncomputable def agreements (q : ℕ) (X : Multiset ℂ) : ℕ :=
  (X.map fun z => powerCount q (z ^ q) X).sum

private theorem constant_sum (X : Multiset ℂ) (c : ℕ) :
    (X.map fun _ => c).sum = X.card * c := by
  simp [Multiset.map_const']

theorem agreements_lower (q : ℕ) (X : Multiset ℂ) : X.card ≤ agreements q X := by
  conv_lhs => rw [← Nat.mul_one X.card, ← constant_sum]
  exact Multiset.sum_map_le_sum_map _ _ fun z hz =>
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hz)

theorem agreements_add (q : ℕ) (X Y : Multiset ℂ) :
    agreements q X + agreements q Y ≤ agreements q (X + Y) := by
  rw [agreements, agreements, agreements, Multiset.map_add, Multiset.sum_add]
  exact Nat.add_le_add
    (Multiset.sum_map_le_sum_map _ _ fun z _ => by rw [powerCount_add]; omega)
    (Multiset.sum_map_le_sum_map _ _ fun z _ => by rw [powerCount_add]; omega)

theorem agreements_constant {X : Multiset ℂ} {a : ℂ} (h : ∀ z ∈ X, z ^ q = a) :
    agreements q X = X.card * X.card := by
  have total : powerCount q a X = X.card := by
    unfold powerCount
    conv_rhs => rw [← Multiset.card_map (· ^ q)]
    apply Multiset.count_eq_card.mpr
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    exact (h w hw).symm
  rw [agreements, ← constant_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun z hz => by rw [h z hz, total]))

theorem agreements_cycle (qp : q.Prime) (a : ℂ) :
    agreements q (cycleBag q a) = q * q := by
  rw [agreements_constant (fun _ h => cycle_power qp h), card_cycleBag]

theorem agreements_seventh (S : Finset (Fin 7)) :
    agreements 7 (seventhBag S) = S.card * S.card := by
  have h (z : ℂ) (hz : z ∈ seventhBag S) : z ^ 7 = 1 := seventh_letters (dvd_refl 7) _ z hz
  rw [agreements_constant h, seventh_card]

variable [Group G] {A B : G → ℂ}

theorem agreement_total (hk : 0 < k) (row : IsRow k A) (q : ℕ) :
    ∑ t, powerCount q 1 (products t A) = agreements q (rowBag A) := by
  have eq (x y : G) : (A x * star (A y)) ^ q = 1 ↔ A y ^ q = A x ^ q := by
    rw [star_eq_inv hk.ne' (row y), ← div_eq_mul_inv, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero hk.ne' (row y))), eq_comm]
  simp only [products, powerCount_row, eq]
  rw [sum_comm, agreements, rowBag, Multiset.map_map]
  change _ = ∑ x, powerCount q (A x ^ q) (rowBag A)
  apply sum_congr rfl
  intro x _
  rw [powerCount_row]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if A y ^ q = A x ^ q then 1 else 0)

/-- A per-lag cap on subgroup terms limits the two row totals.
The corrections are included at every lag, including the identity. -/
theorem agreements_limit (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B) (q : ℕ)
    {c : ℕ} (cap : ∀ t : G, t ≠ 1 → powerCount q 1 (rowBag (correctedList A B t)) ≤ c) :
    2 * Fintype.card G + agreements q (rowBag A) + agreements q (rowBag B) ≤
      (Fintype.card G - 1) * c + 2 * (Fintype.card G + 1) := by
  classical
  let f := fun t => powerCount q 1 (rowBag (correctedList A B t))
  have all : ∑ t, f t =
      2 * Fintype.card G + agreements q (rowBag A) + agreements q (rowBag B) := by
    simp only [f, corrected_count, sum_add_distrib, agreement_total hk hA,
      agreement_total hk hB,
      sum_const, card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card G) 2]
  have off := sum_le_card_nsmul (univ.erase 1) f c (fun t ht => cap t (mem_erase.mp ht).1)
  rw [card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at off
  rw [← all, ← sum_erase_add _ f (mem_univ 1), ← corrected_length A B 1]
  exact Nat.add_le_add off (powerCount_le _ _ _)

end ConductorDescent.SmallNorm
