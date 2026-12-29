module

public import RFT21DeletionWeightsInterface
public import Mathlib.Data.Fintype.Card

public section

/- Surviving addresses are a subtype of the original marks.
   No quotient by permutations or collapsed parallel labels. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Indices remaining after deletion of one element. -/
abbrev Rest (e : ι) := {i : ι // i ≠ e}
/-- Restriction of a family to the remaining indices. -/
abbrev trim {R : Type*} (e : ι) (f : ι → R) (k : Rest e) : R := f k.val

/-- Extension of a family by a prescribed value at the omitted index. -/
@[expose] def place {R : Type*} (e : ι) (a : R) (f : Rest e → R) (i : ι) : R :=
  if h : i = e then a else f ⟨i,h⟩

omit [Fintype ι] in
theorem placed {R : Type*} (e : ι) (a : R) (f : Rest e → R) :
    place e a f e = a := by simp [place]

omit [Fintype ι] in
theorem stayed {R : Type*} (e : ι) (a : R) (f : Rest e → R) (k : Rest e) :
    place e a f k.val = f k := by simp [place,k.property]

omit [Fintype ι] in
theorem determine {R : Type*} (e : ι) {f g : ι → R} (at_e : f e = g e)
    (at_k : ∀ k : Rest e, f k.val = g k.val) : f = g := by
  funext i
  by_cases h : i = e
  · exact h.symm ▸ at_e
  · exact at_k ⟨i,h⟩

theorem rest_sum {R : Type*} [AddCommMonoid R] (e : ι) (f : ι → R) :
    (∑ i, f i) = f e + ∑ k : Rest e, f k.val := by
  have step (i : ι) : f i = (if i = e then f i else 0) +
      ∑ k : Rest e, if k.val = i then f k.val else 0 := by
    by_cases h : i = e
    · subst i
      simp [fun k : Rest e => k.property]
    · let k : Rest e := ⟨i,h⟩
      rw [ite_eq_right h,zero_add,Finset.sum_eq_single_of_mem
        (f:=fun j : Rest e => if j.val = i then f j.val else 0)
        k (Finset.mem_univ _) (fun j _ hj => ite_eq_right (fun eq => hj (Subtype.ext eq)))]
      simp [k]
  calc
    _ = ∑ i, ((if i = e then f i else 0) +
        ∑ k : Rest e, if k.val = i then f k.val else 0) :=
      Finset.sum_congr rfl fun i _ => step i
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp

theorem rest_card (e : ι) : Fintype.card ι = Fintype.card (Rest e) + 1 := by
  have h := rest_sum e (fun _ => (1 : ℕ))
  simpa [add_comm] using h

variable {o e : ι}
/-- The original anchor viewed in the smaller index set. -/
abbrev anchor (ne : e ≠ o) : Rest e := ⟨o,Ne.symm ne⟩

theorem trim_admissible (ne : e ≠ o) :
    Admissible (trim e (residual o e)) := by
  have total := residual_total o e
  rw [rest_sum e,residual_at ne,zero_add] at total
  refine check_away (anchor ne) _ total ?_
  intro H hit away
  have one (k : Rest e) (hk : k ∈ H) : trim e (residual o e) k = 1 := by
    have ho : k.val ≠ o := fun h => away ((show k = anchor ne from Subtype.ext h) ▸ hk)
    simp [trim,residual,light,ho,k.property]
  rw [Finset.sum_congr rfl one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hit))

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
