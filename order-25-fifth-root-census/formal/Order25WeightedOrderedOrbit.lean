module

public import Order25WeightedCycleProduct
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! Enumerate the orbit of a label in the order induced by its successor permutation. -/

public section
noncomputable section

namespace LegendrePairs.Order25.WeightedOrbit

open Equiv Equiv.Perm

variable {I : Type*} [Fintype I]

/-- Restrict the permutation to the cycle containing x. -/
def orbitNext (f : Perm I) (x : I) :
    {y : I // f.SameCycle x y} → {y : I // f.SameCycle x y} :=
  fun y => ⟨f y.val, y.property.apply_right⟩

omit [Fintype I] in
theorem orbitNext_val (f : Perm I) (x : I) (y : {y : I // f.SameCycle x y}) :
    (orbitNext f x y).val = f y.val :=
  by rfl

/-- Enumerate the cycle of x in forward order, including the singleton case. -/
def orderedOrbit (f : Perm I) (x : I) :
    Σ n : ℕ, OrderedCycle (orbitNext f x) n := by
  classical
  let s : Finset I := if f x = x then {x} else (f.cycleOf x).supportFinset
  have mem (y : I) : y ∈ s ↔ f.SameCycle x y := by
    by_cases h : f x = x
    · simp only [s, ite_eq_left h, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact SameCycle.refl f _
      · rintro ⟨k, rfl⟩
        exact zpow_apply_eq_self_of_apply_eq_self h k
    · simpa only [s, ite_eq_right h] using
        (mem_supportFinset_cycleOf_iff' (f := f) (y := y) h)
  have hs : f.IsCycleOn (s : Set I) := by
    by_cases h : f x = x
    · simpa only [s, ite_eq_left h, Finset.coe_singleton] using
        (isCycleOn_singleton (f := f) (a := x)).mpr h
    · simpa only [s, ite_eq_right h] using isCycleOn_supportFinset_cycleOf f x
  have hx : x ∈ s := (mem x).mpr (SameCycle.refl f x)
  let n := s.card - 1
  have hn : n + 1 = s.card :=
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)
  let site : Fin (n + 1) → {y : I // f.SameCycle x y} := fun i =>
    ⟨(f ^ i.val) x, by exact ⟨(i.val : ℤ), by rw [zpow_natCast]⟩⟩
  have inj : Function.Injective site := by
    intro i j e
    apply Fin.ext
    apply hs.injOn_pow_apply hx
    · exact hn ▸ i.isLt
    · exact hn ▸ j.isLt
    · exact congrArg Subtype.val e
  have surj : Function.Surjective site := by
    intro y
    obtain ⟨k, hk, he⟩ := hs.exists_pow_eq hx ((mem y.val).mpr y.property)
    exact ⟨⟨k, hn.symm ▸ hk⟩, Subtype.ext he⟩
  refine ⟨n, ⟨Equiv.ofBijective site ⟨inj, surj⟩, ?_, ?_⟩⟩
  · intro i
    apply Subtype.ext
    change f ((f ^ i.val) x) = (f ^ (i.val + 1)) x
    rw [pow_succ', Equiv.Perm.mul_apply]
  · apply Subtype.ext
    change f ((f ^ n) x) = (f ^ (0 : ℕ)) x
    calc
      _ = (f ^ (n + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = x := by rw [hn]; exact hs.pow_card_apply hx
      _ = _ := by simp

end LegendrePairs.Order25.WeightedOrbit
end
