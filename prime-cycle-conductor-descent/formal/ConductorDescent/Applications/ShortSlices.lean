module

public import ConductorDescent.Boundary.Slices
import Mathlib.Data.Nat.Squarefree

/-!
# Separating repeated and large prime factors

A vanishing list splits at a repeated prime into vanishing slices.
At a simple prime larger than the list length the slices of such a
list have the same sum, and an empty one makes every slice vanish.
-/

public section

namespace ConductorDescent

open Boundary

variable {N L k r m : ℕ}

private theorem extra_prime (hL : 0 < L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ N → p ∣ L) (hn : ¬ k ∣ L) :
    ∃ p m : ℕ, p.Prime ∧ k = p * m ∧ (p ∣ m ∨ N < p) := by
  by_cases hs : Squarefree k
  · by_cases he : ∃ p, Nat.Prime p ∧ p ∣ k ∧ N < p
    · obtain ⟨p, hp, ⟨m, hm⟩, hl⟩ := he
      exact ⟨p, m, hp, hm, Or.inr hl⟩
    exfalso
    apply hn
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hL.ne']
    intro p hp
    obtain ⟨h₁, h₂, _⟩ := Nat.mem_primeFactors.mp hp
    have h₃ : p ≤ N := le_of_not_gt fun hg => he ⟨p, h₁, h₂, hg⟩
    exact Nat.mem_primeFactors.mpr ⟨h₁, hc p h₁ h₂ h₃, hL.ne'⟩
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, a, ha⟩ := hs
    rw [Nat.mul_assoc] at ha
    exact ⟨p, p * a, hp, ha, Or.inl (dvd_mul_right _ _)⟩

private theorem equal_slices_vanish (Y : Fin r → Multiset ℂ)
    (hc : ∑ i, (Y i).card < r) (he : ∀ i j, (Y i).sum = (Y j).sum) :
    ∀ i, (Y i).sum = 0 := by
  have hm : ∃ i, (Y i).card = 0 := by
    by_contra! hn
    have hle : (∑ _i : Fin r, 1 : ℕ) ≤ ∑ i, (Y i).card :=
      Finset.sum_le_sum fun i _ => Nat.pos_of_ne_zero (hn i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one] at hle
    exact hc.not_ge hle
  obtain ⟨j, hj⟩ := hm
  intro i
  rw [he i j, Multiset.card_eq_zero.mp hj, Multiset.sum_zero]

private theorem vanishing_slices {X : Multiset ℂ} (hX : AllLetters (r * m) X)
    (hz : X.sum = 0) (hc : X.card ≤ N) (hr : r.Prime) (hm : 0 < m)
    (hd : r ∣ m ∨ N < r) :
    ∃ (Y : Fin r → Multiset ℂ) (s : Fin r → ℂ),
      X = (∑ i, (Y i).map (fun z => s i * z)) ∧
      (∀ i, AllLetters m (Y i)) ∧ ∀ i, (Y i).sum = 0 := by
  by_cases h : r ∣ m
  · obtain ⟨Y, he, hl, hv⟩ := split_repeated hr hm h hX hz
    exact ⟨Y, _, he, hl, hv⟩
  · obtain ⟨Y, he, hl, hv⟩ :=
      split_coprime hr hm (hr.coprime_iff_not_dvd.mpr h) hX hz
    refine ⟨Y, _, he, hl, equal_slices_vanish Y ?_ hv⟩
    rw [← weight_of_slices Y _ he]
    exact hc.trans_lt (hd.resolve_left h)

/-- If the alphabet fails to divide a multiple of all its primes up to the
length bound, a vanishing list splits into rotations of shorter-alphabet
vanishing lists within the same length bound. -/
theorem short_slices (hk : 0 < k) (hL : 0 < L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ N → p ∣ L) (hn : ¬ k ∣ L)
    {X : Multiset ℂ} (hX : AllLetters k X) (hz : X.sum = 0) (hw : X.card ≤ N) :
    ∃ m r : ℕ, 0 < m ∧ m < k ∧ m ∣ k ∧ ∃ (Y : Fin r → Multiset ℂ) (s : Fin r → ℂ),
      X = (∑ i, (Y i).map (fun z => s i * z)) ∧
      ∀ i, AllLetters m (Y i) ∧ (Y i).sum = 0 ∧ (Y i).card ≤ N := by
  obtain ⟨r, m, hr, rfl, hd⟩ := extra_prime hL hc hn
  have hm := Nat.pos_of_mul_pos_left hk
  have hl : m < r * m := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hm
  obtain ⟨Y, s, he, hy, hv⟩ := vanishing_slices hX hz hw hr hm hd
  refine ⟨m, r, hm, hl, dvd_mul_left _ _, Y, s, he, fun i => ⟨hy i, hv i, ?_⟩⟩
  rw [weight_of_slices Y s he] at hw
  exact (Finset.single_le_sum (f := fun i => (Y i).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw

end ConductorDescent
