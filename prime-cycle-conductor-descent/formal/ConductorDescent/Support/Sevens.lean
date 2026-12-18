module

public import ConductorDescent.Statements.ShortConjugates
import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.OddClassification
import ConductorDescent.SmallNorm.RelativePowers
import ConductorDescent.Boundary.Partition

/-!
# The companion sum when one row vanishes

In a difference triple modulo seven, each nonzero difference has a unique
starting point. For literal containment we apply the shortage bound to the
specified three or four letters without changing the phase of the row.
-/

public section

namespace ConductorDescent

open Boundary SmallNorm Finset

universe u

private theorem directed {S : Finset (Fin 7)} (h : DifferenceTriple S) : AllSix S := by
  intro j hj
  obtain ⟨i, eq⟩ := Finset.card_eq_one.mp (h.2 j hj)
  have one : i ∈ S ∧ i + j ∈ S := mem_filter.mp (eq.symm ▸ mem_singleton_self i)
  refine ⟨(i+j, i), ⟨one.2, one.1, add_sub_cancel_left i j⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, rfl⟩
  have e : y + (x - y) = x := add_sub_cancel _ _
  have mem : y ∈ S.filter (fun a => a + (x-y) ∈ S) := mem_filter.mpr ⟨hy, e.symm ▸ hx⟩
  have m : y = i := mem_singleton.mp (eq ▸ mem)
  subst i
  exact Prod.ext e.symm rfl

private theorem shapes {k : ℕ} {z : ℂ} (ho : Odd k) (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) : NormTwoTypes k z := by
  rcases norm_two ho hz two with ⟨sd, a, ha, S, len, choice⟩ | h
  · refine .inl ⟨sd, a, ha, S, len, directed (seventh_differences len ?_), choice⟩
    rcases choice with h | h
    · exact drop_phase ho.pos ha h two
    have e := drop_phase ho.pos ha h two
    rwa [seventh_complement, star_neg, neg_mul_neg] at e
  exact .inr h

private theorem literal (G : Type u) [Fintype G] : LiteralSevens G := by
  intro _ size k hk least B row a ha S card _ T hT D eq
  have odd : Odd k := Nat.not_even_iff_odd.mp fun even => by
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (even_iff_two_dvd.mp even)
    omega
  have sd : 7 ∣ k := least ▸ Nat.minFac_dvd k
  have terms : AllLetters k D := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    have h := letter_of_dvd sd (letter_pow (j := i.val) (root_primitive 7 (by decide)).pow_eq_one)
    change (a * root 7 ^ i.val) ^ k = 1
    rw [mul_pow, ha, h, one_mul]
  have small : D.card ≤ 4 := by
    rw [show D = _ from rfl, Multiset.card_map]
    change T.card ≤ 4
    simp only [mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl
    · omega
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨Y, hy, form⟩ := literal_remainder odd least.symm (letters_rowBag B row)
    (by rw [card_rowBag]; exact size) terms small eq.symm
  rw [form, add_tsub_cancel_left]
  exact ⟨Multiset.le_add_right _ _, hy.partition⟩

/-- Classification, literal containment and both choices of the vanishing row. -/
theorem vanishing_row_types :
  (∀ k : ℕ, 1 < k → Odd k → ∀ z ∈ AddSubgroup.closure (roots k), ‖z‖ ^ 2 = 2 →
    NormTwoTypes k z) ∧
  (∀ (G : Type u) [Fintype G], LiteralSevens G) ∧
  ∀ (G : Type u) [Group G] [Fintype G] (k : ℕ), 1 < k → Odd k → 1 < Fintype.card G →
    ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
      (rowSum A = 0 → NormTwoTypes k (rowSum B)) ∧
      (rowSum B = 0 → NormTwoTypes k (rowSum A)) ∧
      (11 ≤ k.minFac → rowSum A ≠ 0 ∧ rowSum B ≠ 0) := by
  refine ⟨?_, fun G _ => literal G, ?_⟩
  · intro k _ odd z hz two
    exact shapes odd hz (by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, two,
        Complex.ofReal_ofNat])
  intro G _ _ k hk odd _ A B pair
  have rev : (B, A) ∈ legendrePairs k G :=
    ⟨pair.2.1, pair.1, swap_lags (A := A) (B := B) pair.2.2⟩
  refine ⟨?_, ?_, fun high => ⟨nonzero hk rfl high pair, nonzero hk rfl high rev⟩⟩
  · intro zero
    obtain ⟨h, e⟩ := partner odd.pos pair zero
    exact shapes odd h e
  intro zero
  obtain ⟨h, e⟩ := partner odd.pos rev zero
  exact shapes odd h e

theorem vanishing_row_types_statement : VanishingRowTypes.{u} := vanishing_row_types

end ConductorDescent
