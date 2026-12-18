module

public import ConductorDescent.Applications.PrimePowerCounts
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Indexing the occurrences of a vanishing sum

For each offset below the smaller prime power, match its occurrences to those
of each lift. The matches cover every occurrence, including repeated entries.
-/

public section

namespace ConductorDescent

private theorem index_fibres {ι : Type*} [Fintype ι] {p N : ℕ} (e : ι → ℕ)
    (he : ∀ x, e x < p * N)
    (h : ∀ (r : Fin N) (j : Fin p),
      Fintype.card {x // e x = r.val + N * j.val} = Fintype.card {x // e x = r.val}) :
    ∃ (k : ℕ) (c : Fin k → ℕ) (f : Fin k × Fin p ≃ ι),
      (∀ i, c i < N) ∧ ∀ i j, e (f (i, j)) = c i + N * j.val := by
  let F (r : Fin N) := {x // e x = r.val}
  let L (r : Fin N) (j : Fin p) :=
    Fintype.equivOfCardEq (h r j).symm
  let g : (Σ r, F r) × Fin p → ι := fun y => (L y.1.1 y.2 y.1.2).val
  have hg (r : Fin N) (x : F r) (j : Fin p) :
      e (g (⟨r, x⟩, j)) = r.val + N * j.val := (L r j x).property
  have hi : Function.Injective g := by
    rintro ⟨⟨r, x⟩, j⟩ ⟨⟨s, y⟩, k⟩ hxy
    have heq : finProdFinEquiv (j, r) = finProdFinEquiv (k, s) := by
      apply Fin.ext
      change r.val + N * j.val = s.val + N * k.val
      rw [← hg r x j, ← hg s y k, hxy]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
    have hxy' : x = y := (L r j).injective (Subtype.ext hxy)
    rw [hxy']
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨⟨j, r⟩, hprod⟩ := finProdFinEquiv.surjective (⟨e x, he x⟩ : Fin (p * N))
    have hx : e x = r.val + N * j.val := (congrArg Fin.val hprod).symm
    let y : {t // e t = r.val + N * j.val} := ⟨x, hx⟩
    refine ⟨(⟨r, (L r j).symm y⟩, j), ?_⟩
    exact congrArg Subtype.val ((L r j).apply_symm_apply y)
  let a := (Fintype.equivFin (Σ r, F r)).symm
  let f := (Equiv.prodCongr a (Equiv.refl (Fin p))).trans (Equiv.ofBijective g ⟨hi, hs⟩)
  exact ⟨_, fun i => (a i).1.val, f, fun i => (a i).1.isLt, fun i j => hg _ _ j⟩

/-- A vanishing sum over a prime power can be indexed by an offset for each
cycle and a free digit for each lift of that offset. -/
theorem prime_power_indexing {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (e : ι → ℕ) (he : ∀ x, e x < p ^ (n + 1)) (hz : ∑ x, ζ ^ e x = 0) :
    ∃ (k : ℕ) (c : Fin k → ℕ) (f : Fin k × Fin p ≃ ι),
      (∀ i, c i < p ^ n) ∧ ∀ i j, e (f (i, j)) = c i + p ^ n * j.val := by
  apply index_fibres e (by simpa only [pow_succ'] using he)
  exact fun r j => prime_power_fibre_card hp hζ e he hz r.isLt j.isLt

end ConductorDescent
