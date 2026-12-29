module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

public section

/- Only the infimum and gauge step. The intended Phys predicate is
   exact least level on the chosen physical matrices, not mere containment
   of the entries in the prescribed roots of unity. -/
namespace BHMain.Share

/-- Ratios attained by admissible objects with strictly positive denominator. -/
@[expose] def values {Board : Type*} (Phys : Board → Prop) (Q E : Board → ℝ) : Set ℝ :=
  {x | ∃ H, Phys H ∧ 0 < E H ∧ x = Q H / E H}

theorem inf_zero {Board : Type*} (Phys : Board → Prop) (Q E : Board → ℝ)
    (nonnegative : ∀ H, Phys H → 0 < E H → 0 ≤ Q H)
    (small : ∀ ε : ℝ, 0 < ε → ∃ H, Phys H ∧ 0 < E H ∧ Q H / E H < ε) :
    sInf (values Phys Q E) = 0 := by
  have inhabited : (values Phys Q E).Nonempty := by
    obtain ⟨H, hv, hp, _⟩ := small 1 zero_lt_one
    exact ⟨Q H / E H, H, hv, hp, rfl⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt inhabited ?_ ?_
  · intro x hx
    obtain ⟨H, hv, hp, rfl⟩ := hx
    exact div_nonneg (nonnegative H hv hp) hp.le
  · intro ε he
    obtain ⟨H, hv, hp, hs⟩ := small ε he
    exact ⟨Q H / E H, ⟨H, hv, hp, rfl⟩, hs⟩

theorem inf_one {Board : Type*} (Phys : Board → Prop) (Q E : Board → ℝ)
    (same : ∀ H, Phys H → Q H = E H)
    (witness : ∃ H, Phys H ∧ 0 < E H) :
    sInf (values Phys Q E) = 1 := by
  have all_one : ∀ x ∈ values Phys Q E, x = 1 := by
    intro x hx
    obtain ⟨H, hv, hp, rfl⟩ := hx
    rw [same H hv, div_self hp.ne']
  obtain ⟨H, hv, hp⟩ := witness
  have one : (1 : ℝ) ∈ values Phys Q E :=
    ⟨H, hv, hp, (by rw [same H hv, div_self hp.ne'])⟩
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨1, one⟩
    (fun x hx => (all_one x hx).ge) (fun ε he => ⟨1, one, he⟩)

end BHMain.Share
