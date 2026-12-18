module

public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.ListCycles

/-!
# A forced cycle at each lag

A large block forces one base cycle at every nonidentity lag. If the
remaining length forbids another cycle of the same prime, projection
gives an exact equation for the two row energies.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k q : ℕ} {X : Multiset ℂ}

/-- If the decomposition contains no base q-cycle, every block
contributes at most one qth root. -/
theorem base_or_few (hk : 0 < k) (qp : q.Prime) (cyc : Cycles k X) :
    (∃ a : ℂ, a ^ q = 1 ∧ ∃ Y, Cycles k Y ∧ X = cycleBag q a + Y) ∨
      k.minFac * powerCount q 1 X ≤ X.card := by
  induction cyc with
  | nil => right; simp [powerCount]
  | cons r b rp rd hb tail ih =>
    rcases ih with ⟨a, ha, Y, rem, eq⟩ | few
    · exact .inl ⟨a, ha, _, .cons r b rp rd hb rem, by rw [eq, add_left_comm]⟩
    rw [powerCount_add, Multiset.card_add, card_cycleBag, Nat.mul_add]
    by_cases e : r = q
    · subst r
      by_cases base : b ^ q = 1
      · exact .inl ⟨b, base, _, tail, rfl⟩
      have empty : powerCount q 1 (cycleBag q b) = 0 := by
        apply Multiset.count_eq_zero.mpr
        intro mem
        obtain ⟨z, hz, eq⟩ := Multiset.mem_map.mp mem
        exact base ((cycle_power qp hz).symm.trans eq)
      right
      rw [empty, Nat.mul_zero]
      omega
    have limit := powerCount_other hk.ne' qp rp e 1 hb
    have upper := Nat.mul_le_mul_left k.minFac limit
    have := Nat.minFac_le_of_dvd rp.two_le rd
    right
    omega

/-- Raising a cycle to its own length makes all its letters equal. -/
theorem collapse (qp : q.Prime) (a : ℂ) :
    ((cycleBag q a).map (· ^ q)).sum = (q : ℂ) * a ^ q := by
  unfold cycleBag rowBag
  rw [Multiset.map_map]
  change (∑ i : Fin q, (a * root q ^ i.val) ^ q) = _
  simp only [fun i => cycle_entry_power q a i qp.pos, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- If no cycle of length q can be removed, projection preserves vanishing. -/
theorem retained (qp : q.Prime) (cyc : Cycles k X)
    (absent : ∀ Y : Multiset ℂ, Cycles k Y → q + Y.card = X.card → False) :
    (X.map (· ^ q)).sum = 0 := by
  rcases extract_cycle cyc q with ⟨a, _, Y, rem, eq⟩ | other
  · exact (absent Y rem (by rw [eq, Multiset.card_add, card_cycleBag])).elim
  exact other.powered fun r rp _ ne => (Nat.coprime_primes qp rp).mpr (Ne.symm ne)

variable {G : Type u} [Fintype G] {A B : G → ℂ}

theorem row_power (A : G → ℂ) (q : ℕ) :
    ((rowBag A).map (· ^ q)).sum = rowSum (fun i => A i ^ q) := by
  rw [rowBag, Multiset.map_map]
  rfl

variable [Group G]

/-- A block of length q in either row and a numerical overlap test
force exactly the projected energy from one base cycle per lag. -/
theorem forced_energy (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G)
    (split : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t))) (qp : q.Prime)
    (block : ∃ a : ℂ, q ≤ powerCount q a (rowBag A) ∨ q ≤ powerCount q a (rowBag B))
    (size : 2 * (Fintype.card G + 1) < k.minFac * (2 * q + 2 - Fintype.card G))
    (unique : ∀ Y : Multiset ℂ, Cycles k Y →
      q + (q + Y.card) = 2 * (Fintype.card G + 1) → False) :
    let U := rowSum (fun i => A i ^ q)
    let V := rowSum (fun i => B i ^ q)
    U * star U + V * star V = 2 + (Fintype.card G - 1 : ℕ) * (q : ℂ) := by
  classical
  obtain ⟨a, large⟩ := block
  have point (t : G) (ne : t ≠ 1) :
      ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) := by
    rcases base_or_few hk qp (split t ne) with ⟨b, base, Y, rest, eq⟩ | few
    · have len := congrArg Multiset.card eq
      rw [corrected_length, Multiset.card_add, card_cycleBag] at len
      rw [eq, Multiset.map_add, Multiset.sum_add, collapse qp, base, mul_one,
        retained qp rest (fun Z cz h => unique Z cz (by omega)), add_zero]
    have low : 2 * q + 2 - Fintype.card G ≤ powerCount q 1 (rowBag (correctedList A B t)) := by
      rw [corrected_count]
      have := overlap_bound hk.ne' (A := A) pair.1 q a t
      have := overlap_bound hk.ne' (A := B) pair.2.1 q a t
      omega
    rw [corrected_length] at few
    exact (size.not_ge ((Nat.mul_le_mul_left k.minFac low).trans few)).elim
  have sum := projected_identity hk pair.1 pair.2.1 q
  rw [Finset.sum_congr rfl (fun t ht => point t (Finset.mem_erase.mp ht).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat] at sum
  dsimp only
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact (sub_eq_iff_eq_add.mp sum.symm).trans (add_comm _ _)

end ConductorDescent.SmallNorm
