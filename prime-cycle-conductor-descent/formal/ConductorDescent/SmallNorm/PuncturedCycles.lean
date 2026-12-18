module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.PowerImages

/-!
# Removing prescribed letters from separate cycles

Complete the companion row by adding distinct seventh roots. If the list
does not contain all seven roots, a cycle through an added letter has a
different prime length. It contains no other added letter. Remove that
cycle and repeat with the remaining prescribed letters.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k q : ℕ} {X C : Multiset ℂ} {z : ℂ}

/-- A cycle with the occurrence at the multiplier removed. -/
@[expose]
noncomputable def puncture (q : ℕ) (z : ℂ) : Multiset ℂ := (cycleBag q z).erase z

/-- One punctured cycle for each prescribed multiplier. -/
@[expose]
noncomputable def punctures (q : ℕ) (C : Multiset ℂ) : Multiset ℂ :=
  (C.map (puncture q)).sum

theorem recover_puncture (qp : q.Prime) (z : ℂ) :
    z ::ₘ puncture q z = cycleBag q z := Multiset.cons_erase (cycle_origin qp z)

theorem puncture_card (qp : q.Prime) (z : ℂ) : (puncture q z).card = q - 1 := by
  rw [puncture, Multiset.card_erase_of_mem (cycle_origin qp z), card_cycleBag]
  rfl

theorem punctures_cons (q : ℕ) (z : ℂ) (C : Multiset ℂ) :
    punctures q (z ::ₘ C) = puncture q z + punctures q C := by
  rw [punctures, Multiset.map_cons, Multiset.sum_cons]
  rfl

theorem punctures_card (qp : q.Prime) (C : Multiset ℂ) :
    (punctures q C).card = (q - 1) * C.card := by
  induction C using Multiset.induction_on with
  | empty => simp [punctures]
  | cons x Y ih =>
    rw [punctures_cons, Multiset.card_add, puncture_card qp, ih, Multiset.card_cons,
      Nat.mul_add, mul_one, add_comm]

theorem same_cycle {a b : ℂ} (qp : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (eq : a ^ q = b ^ q) : cycleBag q a = cycleBag q b := by
  have nd : (cycleBag q a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective qp ha) Finset.univ.nodup
  apply Multiset.eq_of_le_of_card_le _ (by simp)
  exact (Multiset.le_iff_subset nd).mpr fun _ hx =>
    cycle_mem qp hb ((cycle_power qp hx).trans eq)

private theorem select_cycle (hk : k ≠ 0) (cyc : Cycles k X) (nz : z ≠ 0) (hit : z ∈ X) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ ∃ Y, Cycles k Y ∧ X = cycleBag q z + Y := by
  induction cyc with
  | nil => simp at hit
  | @cons p a pp dv ha T tail ih =>
    rcases Multiset.mem_add.mp hit with left | right
    · have same := same_cycle pp (letter_ne_zero hk ha) nz (cycle_power pp left).symm
      exact ⟨p, pp, dv, T, tail, by rw [same]⟩
    obtain ⟨q, qp, qd, Y, rest, eq⟩ := ih right
    exact ⟨q, qp, qd, _, Cycles.cons p a pp dv ha rest, by rw [eq, add_left_comm]⟩

/-- Take the punctured block assigned to one marked occurrence in
a chosen decomposition. The remaining list still omits a seventh root. -/
theorem take_mark (hk : k ≠ 0) (distinct : (z ::ₘ C).Nodup)
    (letters : AllLetters 7 (z ::ₘ C)) (cyc : Cycles k (z ::ₘ C + X))
    (miss : ¬cycleBag 7 1 ≤ z ::ₘ C + X) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ 7 ∧ ∃ Y,
      X = puncture q z + Y ∧ Cycles k (C + Y) ∧ ¬cycleBag 7 1 ≤ C + Y := by
  have hz := letters z (Multiset.mem_cons_self _ _)
  have nz := letter_ne_zero (by decide : 7 ≠ 0) hz
  have hit : z ∈ z ::ₘ C + X := Multiset.mem_add.mpr (.inl (Multiset.mem_cons_self _ _))
  obtain ⟨q, qp, qd, W, rest, eq⟩ := select_cycle hk cyc nz hit
  have ne : q ≠ 7 := by
    rintro rfl
    apply miss
    have same := same_cycle qp one_ne_zero nz ((one_pow _).trans (Eq.symm hz))
    rw [eq, same]
    exact le_self_add
  obtain ⟨out, nodup⟩ := Multiset.nodup_cons.mp distinct
  have sub : C ≤ W := by
    apply (Multiset.le_iff_subset nodup).mpr
    intro y hy
    have h : y ∈ z ::ₘ C + X := Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem hy))
    rw [eq] at h
    apply (Multiset.mem_add.mp h).resolve_left
    intro a
    have pow : y ^ 7 = z ^ 7 := (letters y (Multiset.mem_cons_of_mem hy) : y ^ 7 = 1).trans
      (Eq.symm hz)
    have same := Interval.equal_powers ((Nat.coprime_primes qp (by decide)).mpr ne)
      qp.pos (cycle_power qp a) pow
    exact out (same ▸ hy)
  obtain ⟨Y, rfl⟩ := exists_add_of_le sub
  refine ⟨q, qp, qd, ne, Y, ?_, rest, fun le => miss (le.trans (by rw [eq]; exact le_add_self))⟩
  have p := recover_puncture qp z
  rw [← p, Multiset.cons_add, Multiset.cons_add, Multiset.cons_inj_right, add_left_comm] at eq
  exact add_left_cancel eq

/-- Suppose every admissible length other than the smallest costs at least
`gap` extra sites. When two such costs cannot fit there is at most one longer
punctured block. The unmarked cycles are retained in either case. -/
theorem marked_lengths {p gap : ℕ} (hk : k ≠ 0) (pp : p.Prime) (least : p = k.minFac)
    (jump : ∀ q : ℕ, q.Prime → q ∣ k → q ≠ 7 → q ≠ p → p + gap ≤ q)
    (distinct : C.Nodup) (letters : AllLetters 7 C)
    (cyc : Cycles k (C + X)) (miss : ¬cycleBag 7 1 ≤ C + X)
    (size : X.card < (p - 1) * C.card + 2 * gap) :
    (∃ Y, Cycles k Y ∧ X = punctures p C + Y) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ p + gap ≤ q ∧ ∃ z R, C = z ::ₘ R ∧
      ∃ Y, Cycles k Y ∧ X = puncture q z + (punctures p R + Y) := by
  induction C using Multiset.induction_on generalizing X with
  | empty => exact .inl ⟨X, by simpa using cyc, by simp [punctures]⟩
  | cons z C ih =>
    obtain ⟨q, qp, qd, ne, T, form, rest, still⟩ := take_mark hk distinct letters cyc miss
    have lo := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
    rw [form, Multiset.card_add, puncture_card qp, Multiset.card_cons, Nat.mul_add,
      mul_one] at size
    have less : T.card < (p - 1) * C.card + 2 * gap := by omega
    have lower : AllLetters 7 C := fun w hw => letters w (Multiset.mem_cons_of_mem hw)
    rcases ih (Multiset.nodup_cons.mp distinct).2 lower rest still less with
      ⟨Y, tail, eq⟩ | ⟨r, rp, rd, high, w, R, split, Y, tail, eq⟩
    · by_cases same : q = p
      · exact .inl ⟨Y, tail, by rw [form, eq, same, punctures_cons, add_assoc]⟩
      exact .inr ⟨q, qp, qd, jump q qp qd ne same, z, C, rfl, Y, tail, by rw [form, eq]⟩
    have same : q = p := by
      by_contra diff
      have big := jump q qp qd ne diff
      have pos := pp.pos
      rw [split, Multiset.card_cons, Nat.mul_add, mul_one, eq, Multiset.card_add,
        Multiset.card_add, puncture_card rp, punctures_card pp] at size
      omega
    refine .inr ⟨r, rp, rd, high, w, z ::ₘ R, ?_, Y, tail, ?_⟩
    · rw [split, Multiset.cons_swap]
    rw [form, eq, same, punctures_cons, add_assoc, add_left_comm]

end ConductorDescent.SmallNorm
