module

public import RFT21IntervalUnitInterface

public section

/- The signed singleton is exactly the first rank increment,
   including zero when the surviving anchor has become a loop. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

variable (N : ℕ)

theorem singleton_rank (a : Ω) (law : Marginal ρ) (A : Finset Ω) :
    signed N ρ A (insert a ∅) = ((ρ (insert a A) : ℤ) - ρ A) := by
  have z (B : Finset Ω) : raw N ρ B ∅ = (N : ℤ) - (ρ B : ℤ) := by simp [raw]
  rw [signed,raw_split N ρ A ∅ a (by simp),z,z,dim,add_right,Finset.union_empty]
  by_cases eq : ρ (insert a A) = ρ A
  · rw [eq]
    ring
  · have inc : ρ (insert a A) = ρ A + 1 := unit_of_ne law a A eq
    rw [inc, Nat.add_sub_cancel_left]
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem singleton_comparison (law : Marginal ρ) (h : Match ρ A S t V)
    {w : ι → ℂ} (ok : Admissible w) {o : ι} (only_o : ∀ i, i = o) :
    (Module.finrank ℂ (Coords V o w) : ℤ) = signed N ρ A S := by
  have letter : S = insert (t o) ∅ := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,rfl⟩ := h.labels.onto _ hj
      rw [only_o i]
      exact Finset.mem_insert_self _ _
    · intro hj
      have k : j = t o := by simpa using hj
      rw [k]
      exact h.labels.member _
  rw [letter,singleton_rank N (t o) law A]
  by_cases live : ∃ v : V, v.val o ≠ 0
  · obtain ⟨E⟩ := singleton_iso ok only_o live
    have ne : ρ (insert (t o) A) ≠ ρ A := by
      obtain ⟨v,hv⟩ := live
      exact fun z => hv ((bottom h o).mp z v)
    rw [E.toLinearEquiv.finrank_eq,one_dimension,unit_of_ne law (t o) A ne]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  · have loop : ∀ v : V, v.val o = 0 :=
      fun v => Classical.byContradiction fun nz => live ⟨v,nz⟩
    rw [singleton_zero w loop,(bottom h o).mpr loop]
    simp

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
