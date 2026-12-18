module

public import ConductorDescent.SmallNorm.SeventeenRows
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.ListCycles

/-!
# The two projections of one corrected list

A pentagon in the thirty-fifth roots is indexed by its common fifth
power, and a seven-cycle by its common seventh power. The product of
the two index lists is one by telescoping. Their coprime orders force
the product of each list to equal one separately.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k r : ℕ} {X U V : Multiset ℂ} {a : ℂ}

/-- Both projected multiplicities and the exact multiplicity at one. -/
structure AxisCounts (X U V : Multiset ℂ) : Prop where
  ones : X.count 1 = U.count 1 + V.count 1
  five : ∀ z ∈ roots 7, powerCount 5 z X = V.card + 5 * U.count z
  seven : ∀ z ∈ roots 5, powerCount 7 z X = U.card + 7 * V.count z

private theorem identity (hk : 0 < k) (rp : r.Prime) (ha : a ∈ roots k) :
    (cycleBag r a).count 1 = if 1 = a ^ r then 1 else 0 := by
  simpa [powerCount] using count_coprime hk ha rp (Nat.coprime_one_right r) 1

private theorem axes (hk : 0 < k) (legal : AllLetters 35 X)
    (len : LengthCycles k (fun i => i = 5 ∨ i = 7) X) :
    ∃ U V : Multiset ℂ, AxisCounts X U V ∧ X.card = 5 * U.card + 7 * V.card ∧
      X.prod = U.prod * V.prod ∧ U.prod ^ 7 = 1 ∧ V.prod ^ 5 = 1 := by
  induction len with
  | nil =>
    exact ⟨0, 0, ⟨rfl, by simp [powerCount], by simp [powerCount]⟩, by simp⟩
  | cons r a rp _ ha ok _ ih =>
    have nz := letter_ne_zero hk.ne' ha
    have base : a ^ 35 = 1 := legal a (Multiset.mem_add.mpr (.inl (cycle_mem rp nz rfl)))
    obtain ⟨U, V, counts, card, prod, left, right⟩ :=
      ih (fun z hz => legal z (Multiset.mem_add.mpr (.inr hz)))
    rw [Multiset.card_add, card_cycleBag, Multiset.prod_add, card, prod]
    rcases ok with rfl | rfl
    · refine ⟨a ^ 5 ::ₘ U, V, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, right⟩
      · rw [Multiset.count_add, identity hk rp ha, Multiset.count_cons, counts.ones]
        omega
      · intro z hz
        rw [powerCount_add, count_full rp (dvd_refl _) a, counts.five z hz, Multiset.count_cons]
        simp only [eq_comm (a := z)]
        split <;> omega
      · intro z hz
        have eq : z ^ 5 = (a ^ 7) ^ 5 := by rw [← pow_mul, base]; exact hz
        rw [powerCount_add, count_coprime hk ha rp (by decide), ite_eq_left eq,
          counts.seven z hz, Multiset.card_cons]
        omega
      · rw [Multiset.card_cons]
        omega
      · rw [odd_cycle_product (by decide : Odd 5), Multiset.prod_cons, mul_assoc]
      rw [Multiset.prod_cons, mul_pow, ← pow_mul, base, left, one_mul]
    refine ⟨U, a ^ 7 ::ₘ V, ⟨?_, ?_, ?_⟩, ?_, ?_, left, ?_⟩
    · rw [Multiset.count_add, identity hk rp ha, Multiset.count_cons, counts.ones]
      omega
    · intro z hz
      have eq : z ^ 7 = (a ^ 5) ^ 7 := by rw [← pow_mul, base]; exact hz
      rw [powerCount_add, count_coprime hk ha rp (by decide), ite_eq_left eq,
        counts.five z hz, Multiset.card_cons]
      omega
    · intro z hz
      rw [powerCount_add, count_full rp (dvd_refl _) a, counts.seven z hz, Multiset.count_cons]
      simp only [eq_comm (a := z)]
      split <;> omega
    · rw [Multiset.card_cons]
      omega
    · rw [odd_cycle_product (by decide : Odd 7), Multiset.prod_cons, mul_left_comm]
    rw [Multiset.prod_cons, mul_pow, ← pow_mul, base, right, one_mul]

private theorem products_one (l : U.prod ^ 7 = 1) (r : V.prod ^ 5 = 1)
    (unit : U.prod * V.prod = 1) : U.prod = 1 ∧ V.prod = 1 := by
  have h := congrArg (fun z : ℂ => z ^ 5) unit
  rw [mul_pow, r, mul_one] at h
  have first := Interval.equal_powers (by decide : Nat.Coprime 5 7) (by decide)
    h (l.trans (one_pow _).symm)
  rw [first, one_mul] at unit
  exact ⟨first, unit⟩

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {t : G}

/-- Three cycles on each axis and two required copies of one. -/
theorem seventeen_axes (hk : 0 < k) (size : Fintype.card G = 17)
    (hA : IsRow k A) (hB : IsRow k B) (rows : SeventeenRows k A B) (ne : t ≠ 1) :
    ∃ U V : Multiset ℂ, AxisCounts (rowBag (correctedList A B t)) U V ∧
      U.card = 3 ∧ V.card = 3 ∧ U.prod = 1 ∧ V.prod = 1 ∧ 2 ≤ U.count 1 + V.count 1 := by
  have legal : AllLetters 35 (rowBag (correctedList A B t)) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    rcases i with (_ | x) | (_ | x)
    · exact one_pow _
    · exact rows.first.base hk hA _ _
    · exact one_pow _
    exact rows.second.base hk hB _ _
  obtain ⟨U, V, count, len, prod, l, r⟩ := axes hk legal (rows.lags t ne)
  rw [corrected_length, size] at len
  obtain ⟨left, right⟩ := products_one l r (prod.symm.trans (lag_product hk hA hB t))
  refine ⟨U, V, count, by omega, by omega, left, right, ?_⟩
  have eq := corrected_count 1 A B t
  simp only [powerCount, pow_one, Multiset.map_id'] at eq
  rw [count.ones] at eq
  omega

end ConductorDescent.SmallNorm
