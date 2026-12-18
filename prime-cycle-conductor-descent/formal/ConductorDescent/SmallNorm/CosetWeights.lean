module

public import ConductorDescent.SmallNorm.CosetPowers
import ConductorDescent.Interval.SevenCompletion
import ConductorDescent.Interval.Parameters
import ConductorDescent.Boundary.Slices

/-!
# Tests on the 105th roots

Any additive weight that annihilates translated cycles of lengths
three, five and seven annihilates every vanishing list over this
alphabet. Split at seven, compare the slices by completing to
triangles, and replace them all by the same slice.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles Finset

variable {R : Type*} [AddCommGroup R] {W : ℂ → R} {k : ℕ} {X : Multiset ℂ}

/-- The three cycle tests and zero weight outside the base. -/
@[expose]
def CosetWeight (W : ℂ → R) : Prop :=
  (∀ z : ℂ, z ^ 105 ≠ 1 → W z = 0) ∧
  ∀ q : ℕ, q.Prime → q ∣ 105 → ∀ z ∈ roots 105, ((cycleBag q z).map W).sum = 0

private theorem cycles (test : CosetWeight W) (split : Cycles 105 X) : (X.map W).sum = 0 := by
  induction split with
  | nil => simp
  | cons q z qp dv hz _ ih =>
    rw [Multiset.map_add, Multiset.sum_add, ih, add_zero]
    exact test.2 _ qp dv z hz

private theorem shifted (test : CosetWeight W) {a : ℂ} (ha : a ∈ roots 105)
    (split : Cycles 15 X) : ((X.map (fun z => a * z)).map W).sum = 0 := by
  apply cycles test
  induction split with
  | nil => rw [Multiset.map_zero]; exact .nil
  | cons q z qp dv hz _ ih =>
    have eq : (cycleBag q z).map (fun t => a * t) = cycleBag q (a * z) := by
      simp [cycleBag, rowBag, Function.comp_def, mul_assoc]
    rw [Multiset.map_add, eq]
    exact .cons _ _ qp (dv.trans (by decide)) (Interval.root_mul ha
      (letter_of_dvd (by decide) hz)) ih

private theorem same (test : CosetWeight W) {a : ℂ} (ha : a ∈ roots 105)
    {Y : Multiset ℂ} (left : AllLetters 15 X) (right : AllLetters 15 Y) (eq : X.sum = Y.sum) :
    ((X.map (fun z => a * z)).map W).sum = ((Y.map (fun z => a * z)).map W).sum := by
  obtain ⟨Z, legal, _, zero, _, _⟩ := complete_triangles left
  have both {Y : Multiset ℂ} (row : AllLetters 15 Y) (van : (Y + Z).sum = 0) :
      ((Y.map (fun z => a * z)).map W).sum + ((Z.map (fun z => a * z)).map W).sum = 0 := by
    rw [← Multiset.sum_add, ← Multiset.map_add, ← Multiset.map_add]
    exact shifted test ha (fifteen_split
      (fun z hz => (Multiset.mem_add.mp hz).elim (row z) (legal z)) van)
  exact add_right_cancel ((both left zero).trans (both right
    (by rw [Multiset.sum_add, ← eq, ← Multiset.sum_add, zero])).symm)

theorem CosetWeight.base (test : CosetWeight W) (letters : AllLetters 105 X) (zero : X.sum = 0) :
    (X.map W).sum = 0 := by
  have seven := (by decide : Nat.Prime 7)
  have pos := (by decide : 0 < 15)
  obtain ⟨Y, parts, rows, eq⟩ := split_coprime seven pos (by decide) letters zero
  have atZero := parallel_prime_cycles seven pos (Y 0) (fun z hz =>
    letter_of_dvd (by decide : 15 ∣ 7 * 15) (rows 0 z hz))
  let F : Multiset ℂ →+ R :=
    ⟨⟨fun V => (V.map W).sum, by simp⟩, fun _ _ => by simp⟩
  change F X = 0
  rw [parts, ← show F _ = 0 from cycles test atZero, map_sum, map_sum]
  refine sum_congr rfl fun i _ => same test ?_ (rows i) (rows 0) (eq i 0)
  exact letter_pow (letter_pow (root_primitive 105 (by decide)).pow_eq_one)

private theorem filtered {M : Type*} [AddCommMonoid M] (F : ℂ → M) (X : Multiset ℂ) :
    ((X.filter (fun z => z ^ 105 = 1)).map F).sum =
      (X.map (fun z => if z ^ 105 = 1 then F z else 0)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons z Y ih =>
    by_cases h : z ^ 105 = 1 <;> simp [h, ih]

/-- Apply a base test to a vanishing list supported on at most nine
cosets of the 105th roots. -/
theorem CosetWeight.vanish (test : CosetWeight W) (ho : Odd k) (letters : AllLetters k X)
    (zero : X.sum = 0) (few : (powerImage 105 X).card ≤ 9) : (X.map W).sum = 0 := by
  have sum : (X.filter (fun z => z ^ 105 = 1)).sum = 0 := by
    simpa only [Multiset.map_id] using (filtered id X).trans (base_coset_zero ho letters zero few)
  have legal : AllLetters 105 (X.filter (fun z => z ^ 105 = 1)) := by
    intro z hz
    exact (Multiset.mem_filter.mp hz).2
  have hit := test.base legal sum
  rw [filtered] at hit
  have value (z : ℂ) : (if z ^ 105 = 1 then W z else 0) = W z := by
    split
    · rfl
    rename_i ne
    exact (test.1 _ ne).symm
  simpa only [value] using hit

end ConductorDescent.SmallNorm
