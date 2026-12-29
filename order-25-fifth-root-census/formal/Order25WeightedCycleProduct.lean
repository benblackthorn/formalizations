module

public import Order25WeightedOrbitNullity
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp

/-! Characterize nonzero fixed vectors on one cycle by its product of weights. -/

public section
noncomputable section

namespace LegendrePairs.Order25.WeightedOrbit

variable {K I : Type*} [Field K]

/-- The actual vertices of one cycle, each once, in successor order. -/
structure OrderedCycle (next : I → I) (n : ℕ) where
  /-- A bijection indexing the n + 1 vertices in successor order. -/
  site : Fin (n+1) ≃ I
  step : ∀ i : Fin n, next (site i.castSucc) = site i.succ
  close : next (site (Fin.last n)) = site 0

variable {next : I → I} {n : ℕ}

private def atNat (c : OrderedCycle next n) (gain : I → K) (k : ℕ) : K :=
  if h : k < n+1 then gain (c.site ⟨k,h⟩) else 1

private def partialProduct (c : OrderedCycle next n) (gain : I → K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, atNat c gain j

/-- The ordered cycle including its closing edge, not a path prefix. -/
@[expose] def cycleProduct (c : OrderedCycle next n) (gain : I → K) : K :=
  ∏ i : Fin (n+1), gain (c.site i)

private theorem prefix_total (c : OrderedCycle next n) (gain : I → K) :
    partialProduct c gain (n+1) = cycleProduct c gain := by
  unfold partialProduct cycleProduct
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact dite_eq_left i.isLt

private theorem prefix_ne (c : OrderedCycle next n) {gain : I → K}
    (hg : ∀ i, gain i ≠ 0) (k : ℕ) : partialProduct c gain k ≠ 0 := by
  unfold partialProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  unfold atNat
  split
  · exact hg _
  · exact one_ne_zero

private theorem prefix_step (c : OrderedCycle next n) (gain : I → K)
    (i : Fin (n+1)) :
    partialProduct c gain (i.val+1) = partialProduct c gain i.val * gain (c.site i) := by
  unfold partialProduct
  rw [Finset.prod_range_succ]
  simp [atNat, i.isLt]

private theorem solution_read (c : OrderedCycle next n) {gain : I → K}
    (v : Solutions next gain) (k : ℕ) (hk : k < n+1) :
    partialProduct c gain k * v.val (c.site ⟨k,hk⟩) = v.val (c.site 0) := by
  induction k with
  | zero => simp [partialProduct]
  | succ k ih =>
      let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have rule := v.property (c.site j.castSucc)
      change v.val (c.site j.castSucc) =
        gain (c.site j.castSucc) * v.val (next (c.site j.castSucc)) at rule
      rw [c.step] at rule
      change partialProduct c gain (j.val+1) * v.val (c.site j.succ) = _
      have step := prefix_step c gain j.castSucc
      simp only [Fin.val_castSucc] at step
      rw [step, mul_assoc, ← rule]
      exact ih (Nat.lt_trans (Nat.lt_succ_self k) hk)

private theorem closing_read (c : OrderedCycle next n) {gain : I → K}
    (v : Solutions next gain) :
    cycleProduct c gain * v.val (c.site 0) = v.val (c.site 0) := by
  have rule := v.property (c.site (Fin.last n))
  change v.val (c.site (Fin.last n)) =
    gain (c.site (Fin.last n)) * v.val (next (c.site (Fin.last n))) at rule
  rw [c.close] at rule
  have step := prefix_step c gain (Fin.last n)
  rw [Fin.val_last, prefix_total] at step
  rw [step, mul_assoc, ← rule]
  exact solution_read c v n (Nat.lt_succ_self n)

/-- With product one, fixing the value at the original cycle origin gives
one and only one solution; all weights on the cycle must be nonzero. -/
def cycleOneEquiv (c : OrderedCycle next n) {gain : I → K}
    (hg : ∀ i, gain i ≠ 0) (hp : cycleProduct c gain = 1) :
    Solutions next gain ≃ₗ[K] K where
  toFun v := v.val (c.site 0)
  invFun a := ⟨fun i => (partialProduct c gain (c.site.symm i).val)⁻¹ * a, by
    intro i
    obtain ⟨j,rfl⟩ := c.site.surjective i
    by_cases h : j.val < n
    · let k : Fin n := ⟨j.val,h⟩
      have hj : k.castSucc = j := Fin.ext rfl
      rw [← hj]
      change (partialProduct c gain (c.site.symm (c.site k.castSucc)).val)⁻¹ * a =
        gain (c.site k.castSucc) *
          ((partialProduct c gain (c.site.symm (next (c.site k.castSucc))).val)⁻¹ * a)
      simp only [c.step, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ]
      have step := prefix_step c gain k.castSucc
      simp only [Fin.val_castSucc] at step
      rw [step]
      field_simp [prefix_ne c hg k.val, hg (c.site k.castSucc)]
    · have hj : j = Fin.last n :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_gt h))
      subst j
      change (partialProduct c gain (c.site.symm (c.site (Fin.last n))).val)⁻¹ * a =
        gain (c.site (Fin.last n)) *
          ((partialProduct c gain (c.site.symm (next (c.site (Fin.last n)))).val)⁻¹ * a)
      simp only [c.close, Equiv.symm_apply_apply, Fin.val_last, Fin.val_zero]
      have closeProduct : partialProduct c gain n * gain (c.site (Fin.last n)) = 1 := by
        have step := prefix_step c gain (Fin.last n)
        rw [Fin.val_last, prefix_total, hp] at step
        exact step.symm
      have prefix_zero : partialProduct c gain 0 = 1 := by simp [partialProduct]
      rw [prefix_zero, inv_one, one_mul]
      have edge : (partialProduct c gain n)⁻¹ = gain (c.site (Fin.last n)) := by
        calc
          _ = (partialProduct c gain n)⁻¹
              * (partialProduct c gain n * gain (c.site (Fin.last n))) := by
            rw [closeProduct, mul_one]
          _ = _ := by
            rw [← mul_assoc, inv_mul_cancel₀ (prefix_ne c hg n), one_mul]
      rw [edge]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := c.site.surjective i
    change (partialProduct c gain (c.site.symm (c.site j)).val)⁻¹ * v.val (c.site 0) =
      v.val (c.site j)
    rw [Equiv.symm_apply_apply, ← solution_read c v j.val j.isLt, ← mul_assoc,
      inv_mul_cancel₀ (prefix_ne c hg j.val), one_mul]
  right_inv a := by
    change (partialProduct c gain (c.site.symm (c.site 0)).val)⁻¹ * a = a
    simp [partialProduct]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cycle_nontrivial_iff (c : OrderedCycle next n) {gain : I → K}
    (hg : ∀ i, gain i ≠ 0) :
    (∃ v : Solutions next gain, v ≠ 0) ↔ cycleProduct c gain = 1 := by
  constructor
  · rintro ⟨v,hv⟩
    have h0 : v.val (c.site 0) ≠ 0 := by
      intro hz
      apply hv
      apply Subtype.ext
      funext i
      obtain ⟨j,rfl⟩ := c.site.surjective i
      have read := (solution_read c v j.val j.isLt).trans hz
      exact (mul_eq_zero.mp read).resolve_left (prefix_ne c hg j.val)
    exact mul_right_cancel₀ h0 ((closing_read c v).trans (one_mul _).symm)
  · intro hp
    let e := cycleOneEquiv c hg hp
    exact ⟨e.symm 1, fun h => (one_ne_zero : (1 : K) ≠ 0) (by
      simpa using congrArg e h)⟩

end LegendrePairs.Order25.WeightedOrbit
end
