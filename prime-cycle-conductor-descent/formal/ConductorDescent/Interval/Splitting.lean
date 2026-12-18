module

public import ConductorDescent.Interval.Threshold
import ConductorDescent.Boundary.Slices
import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Splitting below the three-prime bound

Separate repeated prime layers first. In a squarefree alphabet split
along its largest prime. Removing the common shortest slice produces
parallel cycles, leaving shorter vanishing sums in the cofactor.
-/

public section

namespace ConductorDescent.Interval

open Boundary Finset

variable {k r m : ℕ} {X : Multiset ℂ}

/-- Reassemble the parallel cycles and lift the vanishing remainders. -/
theorem assemble_slices (rp : r.Prime) (pos : 0 < m) (Y : Fin r → Multiset ℂ)
    (letters : ∀ i, AllLetters m (Y i)) (same : ∀ i j, (Y i).sum = (Y j).sum)
    (u : Fin r) (common : ∀ i, Y u ≤ Y i)
    (lower : ∀ i Z, Z ≤ Y i → Z.sum = 0 → Cycles m Z) :
    Cycles (r * m) (∑ i, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) := by
  choose V eq using fun i => exists_add_of_le (common i)
  have tails (i) : Cycles m (V i) := by
    apply lower i _ (le_add_self.trans_eq (eq i).symm)
    have zero := same i u
    rw [eq i, Multiset.sum_add] at zero
    exact add_eq_left.mp zero
  have common' : AllLetters (r * m) (Y u) :=
    fun z hz => letter_of_dvd (Nat.dvd_mul_left m r) (letters u z hz)
  have split (i : Fin r) (f : ℂ → ℂ) : (Y i).map f = (Y u).map f + (V i).map f :=
    (congrArg (Multiset.map f) (eq i)).trans (Multiset.map_add ..)
  convert! (parallel_prime_cycles rp pos _ common').add (lift_cycles rp.pos pos V tails) using 1
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => split i _)

private theorem descend_slice (rp : r.Prime) (pos : 0 < m)
    (bound : BelowThreshold (r * m) X.card)
    (lower : ∀ l, l < r * m → ∀ {Z : Multiset ℂ}, 0 < l → AllLetters l Z →
      BelowThreshold l Z.card → Z.sum = 0 → Cycles l Z)
    (Y : Fin r → Multiset ℂ) (f : Fin r → ℂ)
    (parts : X = ∑ i, (Y i).map (fun z => f i * z)) (letters : ∀ i, AllLetters m (Y i))
    (i : Fin r) (Z : Multiset ℂ) (le : Z ≤ Y i) (zero : Z.sum = 0) : Cycles m Z := by
  have lt : m < r * m := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right rp.one_lt pos
  have size : Z.card ≤ X.card := by
    rw [weight_of_slices Y f parts]
    exact (Multiset.card_le_card le).trans
      (single_le_sum (f := fun j => (Y j).card) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact lower m lt pos (fun z hz => letters i z (Multiset.mem_of_le le hz))
    (bound.restrict (Nat.dvd_mul_left m r) size) zero

private theorem largest (hk : 1 < k) :
    ∃ r m, r.Prime ∧ k = r * m ∧ ∀ q, q.Prime → q ∣ k → q ≤ r := by
  obtain ⟨m, eq⟩ := Nat.maxPrimeFac_dvd (n := k)
  exact ⟨k.maxPrimeFac, m, Nat.prime_maxPrimeFac_of_one_lt hk, eq,
    fun _ qp qd => Nat.le_maxPrimeFac (by omega) qp qd⟩

/-- If k has at most two distinct prime factors, vanishing sums split at every
length. Otherwise the length condition in `BelowThreshold` suffices. -/
theorem cycles_below_threshold (hk : 0 < k) (letters : AllLetters k X)
    (bound : BelowThreshold k X.card) (zero : X.sum = 0) : Cycles k X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k lower =>
    by_cases one : k = 1
    · subst k
      have eq : X = Multiset.replicate X.card 1 :=
        Multiset.eq_replicate_card.mpr fun z hz => by
          simpa [IsLetter, roots] using letters z hz
      rw [eq, Multiset.sum_replicate] at zero
      have nil : X.card = 0 := by simpa using zero
      rw [Multiset.card_eq_zero.mp nil]
      exact Cycles.nil
    by_cases repeated : ∃ r m : ℕ, r.Prime ∧ k = r * m ∧ r ∣ m
    · obtain ⟨r, m, rp, rfl, dv⟩ := repeated
      have pos := (Nat.mul_pos_iff_of_pos_left rp.pos).mp hk
      obtain ⟨Y, parts, rows, van⟩ := split_repeated rp pos dv letters zero
      have localize := descend_slice rp pos bound lower Y (fun i => root (r * m) ^ i.val) parts rows
      rw [parts]
      simpa only [pow_one] using lift_cycles (a := 1) rp.pos pos Y
        (fun i => localize i _ le_rfl (van i))
    obtain ⟨r, m, rp, rfl, high⟩ := largest (by omega : 1 < k)
    have pos := (Nat.mul_pos_iff_of_pos_left rp.pos).mp hk
    have free : ∀ a b : ℕ, a.Prime → m = a * b → ¬ a ∣ b := by
      intro a b ap eq dv
      apply repeated
      exact ⟨a, r * b, ap, by rw [eq, mul_left_comm], dvd_mul_of_dvd_right dv r⟩
    have cop : ¬ r ∣ m := fun dv => repeated ⟨r, m, rp, rfl, dv⟩
    have lt (b : ℕ) (bp : b.Prime) (bd : b ∣ m) : b < r :=
      lt_of_le_of_ne (high b bp (bd.trans (Nat.dvd_mul_left m r))) (fun e => cop (e ▸ bd))
    obtain ⟨Y, parts, rows, same⟩ := split_coprime rp pos (rp.coprime_iff_not_dvd.mpr cop)
      letters zero
    let f := fun i : Fin r => (root (r * m) ^ m) ^ i.val
    obtain ⟨u, common⟩ := common_slice rp pos free lt Y rows same
      ((weight_of_slices Y f parts) ▸ bound)
    rw [parts]
    exact assemble_slices rp pos Y rows same u common
      (descend_slice rp pos bound lower Y f parts rows)

end ConductorDescent.Interval
