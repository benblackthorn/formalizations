module

public import RFT41C14FiveLine

public section

/- No long-line generator is a hypothesis of the literal endpoint. This leaf concerns rank drop,
not its multiplicity. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {X Y M N : Finset I}

/-- The same live vector must pass every short equation. -/
theorem many (hq : IsPrimitiveRoot q 14) (sep : Disjoint X Y)
    (dim : (X ∪ Y).card = M.card + 1) (F : I → ℂ)
    (live : ∃ x ∈ X ∪ Y, F x ≠ 0)
    (long : ∀ t ∈ M, rowSum (-q) (X ∪ Y) F t = 0) :
    Signed (-q) X Y M N ↔ ∀ n ∈ N,
      rowSum (-q) (X ∪ Y) F n = 2 * rowSum (-q) Y F n := by
  constructor
  · rintro ⟨f,g,nz,pos,neg⟩ n hn
    apply (Five.signed_line hq sep dim F live long n).mp
    refine ⟨f,g,nz,pos,?_⟩
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ neg n hn
  · intro test
    refine ⟨F,F,?_,?_,?_⟩
    · obtain ⟨x,hx,nz⟩ := live
      rcases Finset.mem_union.mp hx with hx|hx
      · exact Or.inl ⟨x,hx,nz⟩
      · exact Or.inr ⟨x,hx,nz⟩
    · intro t ht
      exact (Five.split_sum (-q) sep F t).symm.trans (long t ht)
    · intro n hn
      have h := test n hn
      rw [Five.split_sum (-q) sep F n] at h
      linear_combination h

end RF.T41.Fourteen.Rows.Six
