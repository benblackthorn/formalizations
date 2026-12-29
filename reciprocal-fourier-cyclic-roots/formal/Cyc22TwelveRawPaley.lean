module

public import Cyc22TwelveCancel
public import Cyc22TwelveGapRigid

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

open Polynomial

namespace ColumnFrame
variable {V : Shore} (c : ColumnFrame V)

theorem raw_paley (hm : majority V < 9)
    (hf : SixField.Fault 7 2 (keys V 0) (keys V 1)) :
    ∃ i ∉ c.singles, ∃ σ : K, Gap.pm σ ∧
      ∀ x ∈ c.singles, keySign V x = σ * (x-i)^5 := by
  obtain ⟨H,hd,he⟩ := c.interpolate hf
  obtain ⟨⟨x,hx,hp⟩,⟨y,hy,hn⟩⟩ := c.opposite_signs hm
  have hs : ∀ z ∈ c.singles, Gap.pm (H.eval z) := by
    intro z hz
    rw [he z hz]
    exact key_pm _ _
  have h1 : H ≠ 1 := by
    intro e
    have h := (he y hy).trans hn
    rw [e, eval_one] at h
    exact (by decide : (1:K) ≠ -1) h
  have h2 : H ≠ -1 := by
    intro e
    have h := (he x hx).trans hp
    rw [e, eval_neg, eval_one] at h
    exact (by decide : (-1:K) ≠ 1) h
  obtain ⟨i,hi,h⟩ := Gap.rigid c.singles_size H hd hs h1 h2
  rcases h with h | h
  · refine ⟨i,hi,1,Or.inl rfl,fun z hz => ?_⟩
    rw [← he z hz,h,Gap.eta_at,one_mul]
  · refine ⟨i,hi,-1,Or.inr rfl,fun z hz => ?_⟩
    rw [← he z hz,h,eval_neg,Gap.eta_at,neg_one_mul]

theorem centre {w i : K} (hi : i ∉ c.singles) :
    c.toKey w i = 0 ∨ c.toKey w i = c.left w ∨ c.toKey w i = c.right w := by
  by_cases h : i = c.u
  · exact Or.inl (by simp [h,toKey])
  by_cases e : i = c.a
  · exact Or.inr (Or.inl (congrArg (c.toKey w) e))
  by_cases k : i = c.b
  · exact Or.inr (Or.inr (congrArg (c.toKey w) k))
  exact (hi ((c.on_single (x := i)).mpr ⟨h,e,k⟩)).elim

theorem interior {w y : K} (hw : w ≠ 0) (h0 : y ≠ 0)
    (h1 : y ≠ c.left w) (h2 : y ≠ c.right w) :
    c.fromKey w y ∈ c.singles := by
  apply (c.on_single (x := c.fromKey w y)).mpr
  refine ⟨?_,?_,?_⟩
  · intro e
    exact h0 ((c.to_from hw y).symm.trans ((congrArg (c.toKey w) e).trans
      (by simp [toKey])))
  · intro e
    exact h1 ((c.to_from hw y).symm.trans (congrArg (c.toKey w) e))
  · intro e
    exact h2 ((c.to_from hw y).symm.trans (congrArg (c.toKey w) e))

end ColumnFrame

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
