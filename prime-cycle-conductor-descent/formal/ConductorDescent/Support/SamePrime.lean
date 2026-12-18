module

public import ConductorDescent.Statements.RangeAgreement
import ConductorDescent.Support.UniformLengths
import ConductorDescent.Further.Range.Mixed
import ConductorDescent.Further.Range.BothPositive
import ConductorDescent.Interval.AssemblyBags

/-!
# The signs and the common prime
-/

public section

namespace ConductorDescent

open Boundary ConductorDescent.Interval Interval.Time Further.Range Finset
open scoped Classical

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
private theorem signs (h : RowLength k r A) : Minus k r A ∨ Plus k r A := by
  obtain ⟨_, _, U, dec, all⟩ := h
  rcases dec with ⟨neg, hx⟩ | ⟨pos, X, eq, hx⟩
  · exact Or.inl ⟨neg, hx.restrict_lengths all⟩
  rw [← Multiset.singleton_add] at eq
  exact Or.inr ⟨pos, X, eq, hx.restrict_lengths all⟩

private theorem swapped_limits (lim : Limits k p A B) (hb : IsRow k B) : Limits k p B A := by
  refine ⟨lim.odd, lim.least, lim.lo, lim.small, hb, ?_⟩
  intro t ne
  rw [Assembly.corrected, add_comm (products t B), ← Assembly.corrected]
  exact lim.lists t ne

theorem common_length :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r s, RowLength k r A → RowLength k s B →
      (r ≠ s → rowSum A = -rowSum B) ∧ (∀ L, LagLists k A B L → r = s) := by
  intro G _ _ k p range A B ha hb r s u v
  obtain ⟨hk, least, lo, size, small⟩ := range
  have short := small.short lo
  have limit (L) (split : LagLists k A B L) : Limits k p A B :=
    split.bounds ⟨hk, least, lo, size, small⟩ ha
  rcases signs u with a | a <;> rcases signs v with b | b
  · have same := single_divisor least (Nat.succ_pos _) (by omega)
      v.1 v.2.1 b.length u.1 u.2.1 a.length
    exact ⟨fun ne => (ne same).elim, fun _ _ => same⟩
  · exact ⟨fun _ => by rw [a.1, b.1], fun L h =>
      (different_signs (limit L h) hb size u.1 u.2.1 a v.1 v.2.1 b).elim⟩
  · exact ⟨fun _ => by rw [a.1, b.1, neg_neg], fun L h =>
      (different_signs (swapped_limits (limit L h) hb) ha size v.1 v.2.1 b u.1 u.2.1 a).elim⟩
  have same := single_divisor (n := Fintype.card G - 1) least (by omega) (by omega)
    v.1 v.2.1 b.length u.1 u.2.1 a.length
  exact ⟨fun ne => (ne same).elim, fun _ _ => same⟩

theorem common_signs :
  ∀ (G : Type u) [Group G] [Fintype G] (k p : ℕ), LargeRange k p (Fintype.card G) →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ r, RowLength k r A → RowLength k r B → ∀ L, LagLists k A B L →
      rowSum A = -1 ∧ rowSum B = -1 ∧
      ∀ t, t ≠ 1 → ∀ c ∈ L t, c.1 = r := by
  intro G _ _ k p range A B ha hb r u v L h
  have lim := h.bounds range ha
  obtain ⟨hk, least, lo, size, small⟩ := range
  rcases signs u with a | a <;> rcases signs v with b | b
  · refine ⟨a.1, b.1, fun t ne => (h t ne).agree (by omega) least u.1 u.2.1
      (negative_lags lim hb u.1 u.2.1 a b t ne) ?_⟩
    rw [corrected_length]
    exact small.short lo
  · exact (different_signs lim hb size u.1 u.2.1 a v.1 v.2.1 b).elim
  · exact (different_signs (swapped_limits lim hb) ha size v.1 v.2.1 b u.1 u.2.1 a).elim
  exact (both_positive lim (least ▸ Nat.minFac_prime hk.ne') hb size u.1 u.2.1 a b).elim

theorem common_length_statement : CommonLength.{u} := common_length

theorem common_signs_statement : CommonSigns.{u} := common_signs

end ConductorDescent
