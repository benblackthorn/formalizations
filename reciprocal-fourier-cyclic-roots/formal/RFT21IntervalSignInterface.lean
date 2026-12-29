module

public import RFT21IntervalCarryInterface
public import RFT21CapSplitInterface

public section

/- Signed recurrence, with the contracted child first to agree
   with the X_e=0 factor. The old offset N never changes. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Interval
open Minor Cap
open scoped BigOperators Classical

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
variable {ρ : Finset Ω → ℕ} {A S : Finset Ω}
variable {V : Submodule ℂ (ι → ℂ)} {t : ι → Ω}

variable (N : ℕ)

theorem signed_split (h : Marginal ρ) (a : Ω) (he : a ∉ S)
    (bot : ρ (insert a A) = ρ A + 1)
    (flat : ρ (insert a (A ∪ S)) = ρ (A ∪ S)) :
    signed N ρ A (insert a S) =
      signed N ρ (insert a A) S + signed N ρ A S := by
  have left : dim ρ A S = dim ρ A (insert a S) := by
    rw [dim,dim,add_right,flat]
  have right : dim ρ (insert a A) S = dim ρ A (insert a S) - 1 := by
    rw [dim,dim,add_left,add_right,bot]
    exact (Nat.sub_sub _ _ _).symm
  have pos : 0 < dim ρ A (insert a S) := by
    have m := h.mono (Finset.insert_subset_insert a (grow A S))
    rw [bot] at m
    rw [dim,add_right]
    exact Nat.sub_pos_of_lt (Nat.lt_of_succ_le m)
  unfold signed
  rw [raw_split N ρ A S a he,left,right,
    Nat.sub_add_cancel (show 1 ≤ dim ρ A (insert a S) from pos),pow_succ]
  ring

omit [Fintype ι] in
theorem live_sign (h : Match ρ A S t V) (law : Marginal ρ)
    (e : ι) (col : spike e ∉ V) (hit : ∃ v : V, v.val e ≠ 0) :
    signed N ρ A S = signed N ρ (insert (t e) A) (S.erase (t e)) +
      signed N ρ A (S.erase (t e)) := by
  have up : ρ (insert (t e) A) ≠ ρ A := by
    obtain ⟨v,hv⟩ := hit
    exact fun eq => hv ((bottom h e).mp eq v)
  have z := signed_split N law (t e) (show t e ∉ S.erase (t e) by simp)
    (unit_of_ne law (t e) A up) ((top h e).mpr col)
  rwa [Finset.insert_erase (h.labels.member e)] at z

omit [Fintype ι] in
theorem dead_sign (h : Match ρ A S t V) (law : Marginal ρ)
    {o e : ι} (ne : e ≠ o) (bad : spike e ∈ V ∨ ∀ v : V, v.val e = 0) :
    signed N ρ A S = 0 := by
  let W := S.erase (t e)
  have non : W.Nonempty := ⟨t o,Finset.mem_erase.mpr
    ⟨fun eq => ne (h.labels.inj eq.symm),h.labels.member o⟩⟩
  have away : t e ∉ W := by simp [W]
  have z : raw N ρ A (insert (t e) W) = 0 := by
    rcases bad with col | loop
    · have rise : ρ (insert (t e) (A ∪ W)) ≠ ρ (A ∪ W) :=
        fun eq => (top h e).mp eq col
      refine raw_flat N ρ A W (t e) away non 1 ?_
      intro J hJ
      exact unit_of_ne law _ _ fun eq => rise (law.closed (grow_right A hJ) eq)
    · refine raw_flat N ρ A W (t e) away non 0 ?_
      intro J _
      exact law.closed (grow A J) ((bottom h e).mpr loop)
  unfold W at z
  rw [Finset.insert_erase (h.labels.member e)] at z
  rw [signed,z,mul_zero]

end Deletion.Interval
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
