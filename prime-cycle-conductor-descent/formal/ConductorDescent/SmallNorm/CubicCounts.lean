module

public import ConductorDescent.SmallNorm.FibreBases
import ConductorDescent.Interval.ListCycles
import ConductorDescent.SmallNorm.FifteenthFactor
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Multiplicity differences on triples of roots

Suppose the only prime factors of the conductor are three and a
prime q different from three. After taking qth powers the three
counts in a coset of the cube roots have the same differences
modulo q for equal-sum lists of conductor roots. To subtract a list,
append its two other triangle translates.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary ConductorDescent.Interval Finset Ten.Fibre

variable {k q : ℕ} {X Y V W : Multiset ℂ} {a b c : ℂ}

/-- The differences of the three counts agree modulo q in each coset. -/
@[expose]
def SameCounts (q : ℕ) (X Y : Multiset ℂ) : Prop :=
  ∀ a b : ℂ, a ^ 3 = b ^ 3 →
    (powerCount q a X + powerCount q b Y) % q = (powerCount q b X + powerCount q a Y) % q

theorem SameCounts.add (h : SameCounts q X Y) (g : SameCounts q V W) :
    SameCounts q (X + V) (Y + W) := by
  intro a b same
  have u := h a b same
  have v := g a b same
  simp only [powerCount_add]
  rw [add_add_add_comm, add_add_add_comm (powerCount q b X)]
  exact Nat.ModEq.add u v

theorem SameCounts.sum {I : Type} {f g : I → Multiset ℂ}
    (h : ∀ i, SameCounts q (f i) (g i)) (s : Finset I) :
    SameCounts q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SameCounts, powerCount]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

theorem count_scale (hc : c ≠ 0) (a : ℂ) (X : Multiset ℂ) :
    powerCount q a (X.map (c * ·)) = powerCount q (a / c ^ q) X := by
  induction X using Multiset.induction_on with
  | empty => simp [powerCount]
  | @cons x X ih =>
    simp only [powerCount, Multiset.map_cons, Multiset.count_cons, mul_pow] at ih ⊢
    rw [ih]
    simp [div_eq_iff (pow_ne_zero q hc), mul_comm]

theorem SameCounts.scale (h : SameCounts q X Y) (hc : c ≠ 0) :
    SameCounts q (X.map (c * ·)) (Y.map (c * ·)) := by
  intro a b same
  simp only [count_scale hc]
  exact h _ _ (by rw [div_pow, div_pow, same])

private theorem congruent (cop : Nat.Coprime 3 q) (hk : 0 < k)
    (only : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = q)
    (cycles : Cycles k X) (same : a ^ 3 = b ^ 3) :
    powerCount q a X % q = powerCount q b X % q := by
  induction cycles with
  | nil => simp [powerCount]
  | @cons p z pp dv hz Y _ ih =>
    rw [powerCount_add, powerCount_add]
    rcases only p pp dv with rfl | hp
    · rw [count_coprime hk hz pp cop, count_coprime hk hz pp cop, same]
      exact Nat.ModEq.add_left _ ih
    subst p
    rw [count_full pp (dvd_refl q), count_full pp (dvd_refl q)]
    split_ifs <;> simp only [Nat.add_mod _ (powerCount q _ Y), Nat.mod_self,
      Nat.zero_mod, ih]

theorem common_counts (cop : Nat.Coprime 3 q) (hk : 0 < k) (dvd : 3 ∣ k)
    (only : ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = q)
    (hx : AllLetters k X) (hy : AllLetters k Y) (same : X.sum = Y.sum) : SameCounts q X Y := by
  let Z := Y.map (root 3 * ·) + Y.map (root 3 ^ 2 * ·)
  have legal : AllLetters k Z := by
    have part (w : ℂ) (hw : w ∈ roots 3) : AllLetters k (Y.map (w * ·)) := by
      intro x hit
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hit
      change (w * u) ^ k = 1
      rw [mul_pow, show w ^ k = 1 from letter_of_dvd dvd hw, show u ^ k = 1 from hy _ hu, one_mul]
    intro z hz
    exact (Multiset.mem_add.mp hz).elim (part _ prim.pow_eq_one z)
      (part _ (period_cube 2) z)
  have vanish : (Y + Z).sum = 0 := by
    rw [Multiset.sum_add]
    unfold Z
    rw [Multiset.sum_add, Multiset.sum_map_mul_left, Multiset.map_id',
      Multiset.sum_map_mul_left, Multiset.map_id']
    rw [← add_mul, ← one_add_mul, ← add_assoc, third_relation prim, zero_mul]
  have zero : (X + Z).sum = 0 := by
    rw [Multiset.sum_add, same, ← Multiset.sum_add, vanish]
  have xs : AllLetters k (X + Z) := fun z hz => (Multiset.mem_add.mp hz).elim (hx z) (legal z)
  have ys : AllLetters k (Y + Z) := fun z hz => (Multiset.mem_add.mp hz).elim (hy z) (legal z)
  intro a b eq
  have u := congruent cop hk only (cycles_of_two_primes hk only xs zero) eq
  have v := congruent cop hk only (cycles_of_two_primes hk only ys vanish) eq
  simp only [powerCount_add] at u v
  have eq := Nat.ModEq.add (show _ ≡ _ [MOD q] from u)
    (Nat.ModEq.symm (show _ ≡ _ [MOD q] from v))
  rw [add_add_add_comm, add_add_add_comm (powerCount q b X), add_comm (powerCount q b Z)] at eq
  exact Nat.ModEq.add_right_cancel' _ eq

end ConductorDescent.SmallNorm.Time
