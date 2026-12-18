module

public import ConductorDescent.Applications.ShortSlices

/-!
# Reweighting short vanishing sums

Choose an integer divisible by every prime factor of the alphabet
up to the length of the list. A weight depending only on the letter
raised to that integer preserves vanishing. The proof iterates the
prime slices, allowing a different weight after each rotation.
-/

public section

namespace ConductorDescent

open Boundary

variable {N L k : ℕ}

private theorem rotated_weight {Y : Multiset ℂ} (s : ℂ) (F : ℂ → ℂ)
    (h : ∀ H : ℂ → ℂ, (Y.map fun z => H (z ^ L) * z).sum = 0) :
    ((Y.map (fun z => s * z)).map fun z => F (z ^ L) * z).sum = 0 := by
  have he (z : ℂ) : F ((s * z) ^ L) * (s * z) = s * (F (s ^ L * z ^ L) * z) := by
    rw [mul_pow, mul_left_comm]
  rw [Multiset.map_map]
  simp only [Function.comp_apply, he]
  rw [Multiset.sum_map_mul_left, h (fun y => F (s ^ L * y)), mul_zero]

private theorem bag_weight (hk : 0 < k) (hL : 0 < L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ N → p ∣ L)
    {X : Multiset ℂ} (hX : AllLetters k X) (hz : X.sum = 0) (hw : X.card ≤ N)
    (F : ℂ → ℂ) : (X.map fun z => F (z ^ L) * z).sum = 0 := by
  induction k using Nat.strong_induction_on generalizing X F with
  | ind k ih =>
    by_cases hd : k ∣ L
    · have he : X.map (fun z => F (z ^ L) * z) = X.map (fun z => F 1 * z) := by
        refine Multiset.map_congr rfl fun z h => ?_
        rw [show z ^ L = 1 from letter_of_dvd hd (hX z h)]
      rw [he, Multiset.sum_map_mul_left, Multiset.map_id', hz, mul_zero]
    obtain ⟨m, r, hm, hl, hdv, Y, s, he, hy⟩ := short_slices hk hL hc hd hX hz hw
    let f (z : ℂ) := F (z ^ L) * z
    let Z (i : Fin r) := (Y i).map fun z => s i * z
    let φ := (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ).comp (Multiset.mapAddMonoidHom f)
    change φ X = 0
    rw [show X = ∑ i, Z i from he, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    apply rotated_weight (L := L) (s i) F
    intro H
    obtain ⟨hi, hv, hb⟩ := hy i
    exact ih m hl hm (fun p hp hdiv => hc p hp (hdiv.trans hdv)) hi hv hb H

variable {ι : Type*} [Fintype ι]

/-- A vanishing list of roots remains vanishing if each term is weighted
by an arbitrary function of its `L`th power. -/
theorem weighted_short_sum (hk : 0 < k) (hL : 0 < L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ N → p ∣ L)
    {W : ι → ℂ} (hW : IsRow k W) (hz : ∑ x, W x = 0) (hw : Fintype.card ι ≤ N)
    (F : ℂ → ℂ) : ∑ x, F (W x ^ L) * W x = 0 := by
  have he := bag_weight hk hL hc (letters_rowBag W hW) (show (rowBag W).sum = 0 from hz)
    (by rwa [card_rowBag]) F
  rw [rowBag, Multiset.map_map] at he
  exact he

/-- The same conclusion for weights on occurrences, provided they agree
whenever the two letters have the same `L`th power. -/
theorem weighted_occurrences (hk : 0 < k) (hL : 0 < L)
    (hc : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ N → p ∣ L)
    {W : ι → ℂ} (hW : IsRow k W) (hz : ∑ x, W x = 0) (hw : Fintype.card ι ≤ N)
    (P : ι → ℂ) (hp : ∀ i j, W i ^ L = W j ^ L → P i = P j) :
    ∑ i, P i * W i = 0 := by
  classical
  let F (z : ℂ) := if h : ∃ i, W i ^ L = z then P h.choose else 0
  have he (x : ι) : F (W x ^ L) = P x := by
    have h : ∃ i, W i ^ L = W x ^ L := ⟨x, rfl⟩
    unfold F
    rw [dite_eq_left h]
    exact hp _ _ h.choose_spec
  have hh := weighted_short_sum hk hL hc hW hz hw F
  simpa only [he] using hh

end ConductorDescent
