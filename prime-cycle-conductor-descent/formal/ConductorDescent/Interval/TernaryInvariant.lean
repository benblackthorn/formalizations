module

public import ConductorDescent.Interval.TernaryRows
import ConductorDescent.Interval.Cyclic
import ConductorDescent.Boundary.Roots

/-!
# Separating the two ternary classes

In the repeated pair each row has autocorrelation minus one away from the
identity. The first row of the other pair fails this at lag one. Flatness
of both rows is preserved in both directions by every allowed move.
-/

public section

namespace ConductorDescent.Interval.Ternary

open Boundary

/-- Normalized ternary pairs on the cyclic group of order eight. -/
abbrev Pair := ↥(normalizedPairs 3 (CyclicTime 8))

private def Flat (A : CyclicTime 8 → ℂ) : Prop :=
  ∀ t : CyclicTime 8, t ≠ 1 → autocorrelation A t = -1

private def Both (P : CyclicPair 8) : Prop := Flat P.1 ∧ Flat P.2

private theorem flat_translation {A : CyclicTime 8 → ℂ} (hA : IsRow 3 A) (u : CyclicTime 8) :
    Flat (fun x => A (x * u)) ↔ Flat A := by
  unfold Flat
  simp only [fun t => (cyclic_lags 3 8 (by decide) (by decide) A hA t).2.1 u]

private theorem flat_adjoint {A : CyclicTime 8 → ℂ} (hA : IsRow 3 A) :
    Flat (fun x => star (A x⁻¹)) ↔ Flat A := by
  unfold Flat
  simp only [fun t => (cyclic_lags 3 8 (by decide) (by decide) A hA t).1]

private theorem flat_automorphism {A : CyclicTime 8 → ℂ} (hA : IsRow 3 A)
    (σ : CyclicTime 8 ≃* CyclicTime 8) : Flat (A ∘ σ) ↔ Flat A := by
  have reindex (t : CyclicTime 8) := (cyclic_lags 3 8 (by decide) (by decide) A hA t).2.2 σ
  constructor
  · intro h t nt
    obtain ⟨u, rfl⟩ := σ.surjective t
    exact (reindex u).symm.trans (h u (fun e => nt (e ▸ σ.map_one)))
  · intro h t nt
    exact (reindex t).trans (h _ (fun e => nt (σ.injective (e.trans σ.map_one.symm))))

private theorem flat_power {A : CyclicTime 8 → ℂ} (hA : IsRow 3 A)
    {m : ℕ} (hm : m.Coprime 3) : Flat (fun x => A x ^ m) ↔ Flat A := by
  have hd := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hm.symm
  have cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases cases with r | r
  · have fixed (x) : A x ^ m = A x :=
      (pow_eq_pow_of_modEq (show m ≡ 1 [MOD 3] from r) (hA x)).trans (pow_one _)
    simp only [fixed]
  · have conj (x) : A x ^ m = star (A x) := by
      rw [pow_eq_pow_of_modEq (show m ≡ 2 [MOD 3] from r) (hA x),
        star_eq_inv (by decide : 3 ≠ 0) (hA x),
        ← mul_eq_one_iff_eq_inv₀ (letter_ne_zero (by decide : 3 ≠ 0) (hA x)), ← pow_succ]
      exact hA x
    have lag (t : CyclicTime 8) :
        autocorrelation (fun x => A x ^ m) t = star (autocorrelation A t) := by
      simp only [autocorrelation, conj, star_sum, star_mul']
    unfold Flat
    simp only [lag]
    constructor
    · intro h t ht
      simpa only [star_star, star_neg, star_one] using congrArg star (h t ht)
    · intro h t ht
      rw [h t ht, star_neg, star_one]

private theorem both_move {P Q : CyclicPair 8}
    (hp : P ∈ normalizedPairs 3 (CyclicTime 8)) (move : CyclicMove 3 P Q) :
    Both P ↔ Both Q := by
  obtain ⟨⟨ha, hb, _⟩, _⟩ := hp
  rcases move with ⟨u, v, rfl⟩ | ⟨σ, rfl⟩ | ⟨m, hm, rfl⟩ | rfl | rfl | rfl
  · exact and_congr (flat_translation ha u).symm (flat_translation hb v).symm
  · exact and_congr (flat_automorphism ha σ).symm (flat_automorphism hb σ).symm
  · exact and_congr (flat_power ha hm).symm (flat_power hb hm).symm
  · exact and_comm
  · exact and_congr (flat_adjoint ha).symm Iff.rfl
  · exact and_congr Iff.rfl (flat_adjoint hb).symm

private theorem both_class (P : Pair) {Q : CyclicPair 8} (hq : Q ∈ cyclicClass 3 P) :
    Both P.val ↔ Both Q := by
  obtain ⟨q, he, rfl⟩ := hq
  change Relation.EqvGen (fun x y : Pair => CyclicMove 3 x.val y.val) P q at he
  induction he with
  | rel x y h => exact both_move x.2 h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

variable {ω : ℂ}

private theorem first_not_flat (h : IsPrimitiveRoot ω 3) : ¬Flat (row ω first) := by
  intro flat
  have eq := trace_lag h first 1
  dsimp only at eq
  rw [flat _ (by decide), show same first 1 = 4 by decide] at eq
  norm_num at eq

private theorem repeated_flat (h : IsPrimitiveRoot ω 3) : Flat (row ω repeated) := by
  intro t nt
  have eq : autocorrelation (row ω repeated) t + autocorrelation (row ω repeated) t = -2 :=
    (repeated_pair h).1.2.2 t nt
  linear_combination eq / 2

/-- The classes through the printed representatives are disjoint. -/
theorem classes_disjoint (h : IsPrimitiveRoot ω 3) :
    Disjoint (cyclicClass 3 ⟨_, first_pair h⟩) (cyclicClass 3 ⟨_, repeated_pair h⟩) := by
  apply Set.disjoint_left.mpr
  intro Q l r
  have both := (both_class _ r).mp ⟨repeated_flat h, repeated_flat h⟩
  exact first_not_flat h ((both_class _ l).mpr both).1

end ConductorDescent.Interval.Ternary
