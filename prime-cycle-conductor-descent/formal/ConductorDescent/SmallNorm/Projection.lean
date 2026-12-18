module

public import ConductorDescent.SmallNorm.ForcedCycle
public import ConductorDescent.SmallNorm.ThreeLengths
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Counting the contributions left by projection

Group all cycles of the specified length and keep one powered phase
per cycle, with repetitions. Each listed phase still has a witness in
the original multiset. Multiply the sum of the phases over nonidentity
lags by the cycle length to obtain the projected energy minus two.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k q : ℕ} {X : Multiset ℂ} {P : ℕ → Prop}

/-- Projection coprime to the block length preserves vanishing. -/
theorem off_block {p : ℕ} (pp : p.Prime) (dv : p ∣ k) {a : ℂ} (ha : a ∈ roots k)
    (cop : q.Coprime p) : ((cycleBag p a).map (· ^ q)).sum = 0 := by
  have h : LengthCycles k (· = p) (cycleBag p a) := by
    simpa only [add_zero] using LengthCycles.cons p a pp dv ha (P := (· = p)) rfl LengthCycles.nil
  exact h.powered (by rintro _ _ _ rfl; exact cop)

/-- The q-cycles of a decomposition, represented by their projected phases. -/
theorem projection (qp : q.Prime) (cyc : LengthCycles k P X) :
    ∃ L R : Multiset ℂ, AllLetters k L ∧ LengthCycles k (fun r => P r ∧ r ≠ q) R ∧
      X.card = q * L.card + R.card ∧ (X.map (· ^ q)).sum = (q : ℂ) * L.sum ∧
      ∀ z ∈ L, ∃ a ∈ roots k, z = a ^ q ∧ cycleBag q a ≤ X := by
  induction cyc with
  | nil => exact ⟨0, 0, by simp [AllLetters], .nil, by simp⟩
  | @cons r a rp rd ha ok Y _ ih =>
    obtain ⟨L, R, letters, rem, len, sum, hit⟩ := ih
    rw [Multiset.card_add, card_cycleBag, Multiset.map_add, Multiset.sum_add, sum]
    by_cases e : r = q
    · subst r
      refine ⟨a ^ q ::ₘ L, R, ?_, rem, ?_, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | h
        · exact letter_pow ha
        exact letters z h
      · rw [Multiset.card_cons, Nat.mul_add, Nat.mul_one, len]
        omega
      · rw [collapse qp, Multiset.sum_cons, mul_add]
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | h
      · exact ⟨a, ha, rfl, le_self_add⟩
      obtain ⟨b, hb, eq, le⟩ := hit _ h
      exact ⟨b, hb, eq, le.trans le_add_self⟩
    have keep : LengthCycles k (· ≠ q) (cycleBag r a) := by
      simpa only [add_zero] using LengthCycles.cons r a rp rd ha e
        (LengthCycles.nil (P := (· ≠ q)))
    have vanish := keep.powered (u := q)
      (fun _ hp _ ne => (Nat.coprime_primes qp hp).mpr ne.symm)
    refine ⟨L, _, letters, .cons r a rp rd ha ⟨ok, e⟩ rem, ?_, by rw [vanish, zero_add], ?_⟩
    · rw [Multiset.card_add, card_cycleBag, len]
      omega
    intro z hz
    obtain ⟨b, hb, eq, le⟩ := hit z hz
    exact ⟨b, hb, eq, le.trans le_add_self⟩

private theorem rest_length (h : LengthCycles k (fun r => ThreeLengths 13 r ∧ r ≠ 13) X) :
    ∃ a b : ℕ, X.card = 7 * a + 11 * b := by
  induction h with
  | nil => exact ⟨0, 0, rfl⟩
  | cons r _ _ _ _ ok _ ih =>
    obtain ⟨a, b, eq⟩ := ih
    rw [Multiset.card_add, card_cycleBag, eq]
    unfold ThreeLengths at ok
    rcases (show r = 7 ∨ r = 11 by omega) with rfl | rfl
    · exact ⟨a + 1, b, by omega⟩
    exact ⟨a, b + 1, by omega⟩

/-- At lengths 54 and 56 the projected lists have at most two and
one terms, respectively, if the lengths are seven, eleven and thirteen. -/
theorem projection_thirteen (h : LengthCycles k (ThreeLengths 13) X)
    (len : X.card = 54 ∨ X.card = 56) :
    ∃ L : Multiset ℂ, AllLetters k L ∧ L.card ≤ 2 ∧ (X.card = 56 → L.card ≤ 1) ∧
      (X.map (· ^ 13)).sum = 13 * L.sum ∧
      ∀ z ∈ L, ∃ a ∈ roots k, z = a ^ 13 ∧ cycleBag 13 a ≤ X := by
  obtain ⟨L, R, letters, rem, total, sum, hit⟩ := projection (by decide : Nat.Prime 13) h
  obtain ⟨a, b, size⟩ := rest_length rem
  have bound : L.card ≤ 2 ∧ (X.card = 56 → L.card ≤ 1) := by
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨L, letters, bound.1, bound.2, by simpa using sum, hit⟩

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- Sum all nonidentity lag contributions as one multiset of letters.
Every property imposed on each letter is retained. -/
theorem projected_list (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (q c : ℕ) (P : ℂ → Prop)
    (point : ∀ t : G, t ≠ 1 → ∃ L : Multiset ℂ, AllLetters k L ∧ L.card ≤ c ∧
      ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) * L.sum ∧ ∀ z ∈ L, P z) :
    let U := rowSum (fun i => A i ^ q)
    let V := rowSum (fun i => B i ^ q)
    ∃ T : Multiset ℂ, AllLetters k T ∧ T.card ≤ (Fintype.card G - 1) * c ∧
      (q : ℂ) * T.sum = U * star U + V * star V - 2 ∧ ∀ z ∈ T, P z := by
  classical
  let f := fun t => ((rowBag (correctedList A B t)).map (· ^ q)).sum
  have combine (s : Finset G) (away : 1 ∉ s) :
      ∃ T : Multiset ℂ, AllLetters k T ∧ T.card ≤ s.card * c ∧
        (q : ℂ) * T.sum = ∑ t ∈ s, f t ∧ ∀ z ∈ T, P z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [AllLetters]⟩
    | @insert t s ht ih =>
      have h := not_or.mp (mt mem_insert.mpr away)
      obtain ⟨T, letters, len, sum, prop⟩ := ih h.2
      obtain ⟨L, hl, size, eq, valid⟩ := point t (Ne.symm h.1)
      refine ⟨L + T, ?_, ?_, ?_, ?_⟩
      · exact fun z hz => (Multiset.mem_add.mp hz).elim (hl z) (letters z)
      · rw [Multiset.card_add, card_insert_of_notMem ht, Nat.add_mul, Nat.one_mul]
        omega
      · rw [Multiset.sum_add, mul_add, sum, sum_insert ht, ← eq]
      exact fun z hz => (Multiset.mem_add.mp hz).elim (valid z) (prop z)
  obtain ⟨T, letters, len, sum, prop⟩ := combine (univ.erase 1) (notMem_erase _ _)
  rw [card_erase_of_mem (mem_univ _), card_univ] at len
  refine ⟨T, letters, len, ?_, prop⟩
  rw [sum, projected_identity hk hA hB q, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

end ConductorDescent.SmallNorm
