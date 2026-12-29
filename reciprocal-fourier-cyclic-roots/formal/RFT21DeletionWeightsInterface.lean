module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.BooleanAlgebra

public section

/- Admissibility tests all nonempty proper subsets. The deformation
   only needs the half oriented away from the retained anchor o. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A]

/-- Weights sum to zero and no nonempty proper subsum vanishes. -/
@[expose] def Admissible (w : ι → ℂ) : Prop :=
  (∑ i, w i) = 0 ∧ ∀ H : Finset ι, H.Nonempty → H ≠ Finset.univ → (∑ i ∈ H, w i) ≠ 0

theorem split_charge (w : ι → A) (H : Finset ι) :
    (∑ i, w i) = (∑ i ∈ H, w i) + ∑ i ∈ Hᶜ, w i := by
  have cut (B : Finset ι) : (∑ i ∈ B, w i) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∈ B), w i := by
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [cut H,cut Hᶜ,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ H <;> simp [h]

theorem check_away (o : ι) (w : ι → ℂ) (sum : (∑ i, w i) = 0)
    (away : ∀ H : Finset ι, H.Nonempty → o ∉ H → (∑ i ∈ H, w i) ≠ 0) :
    Admissible w := by
  refine ⟨sum,?_⟩
  intro H hH proper
  by_cases h : o ∈ H
  · have nonempty : Hᶜ.Nonempty := by
      by_contra no
      apply proper
      ext i
      constructor
      · exact fun _ => Finset.mem_univ _
      · intro _
        by_contra hi
        exact no ⟨i,Finset.mem_compl.mpr hi⟩
    intro z
    apply away Hᶜ nonempty (by simp [h])
    have s := split_charge w H
    rw [sum,z,zero_add] at s
    exact s.symm
  · exact away H hH h

/-- Nonempty subsets omitting the anchor, excluding the singleton to be removed. -/
@[expose] def paid (o e : ι) : Finset (Finset ι) :=
  Finset.univ.filter (fun H => H.Nonempty ∧ o ∉ H ∧ H ≠ {e})

theorem mem_paid {o e : ι} {H : Finset ι} :
    H ∈ paid o e ↔ H.Nonempty ∧ o ∉ H ∧ H ≠ {e} := by
  simp only [paid,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Weight one except at the anchor and removed index. -/
@[expose] def light (o e : ι) (i : ι) : ℂ := if i = o then 0 else if i = e then 0 else 1

/-- Weights with the anchor adjusted to make the total zero. -/
@[expose] def residual (o e : ι) (i : ι) : ℂ :=
  light o e i - (if i = o then ∑ j, light o e j else 0)

theorem residual_total (o e : ι) : (∑ i, residual o e i) = 0 := by
  simp only [residual,Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem
    (f := fun i => if i = o then ∑ j, light o e j else 0)
    o (Finset.mem_univ _) (fun _ _ h => ite_eq_right h),ite_eq_left rfl,sub_self]

theorem residual_at {o e : ι} (ne : e ≠ o) : residual o e e = 0 := by
  simp [residual,light,ne]

theorem residual_paid {o e : ι} {H : Finset ι} (hh : H ∈ paid o e) :
    (∑ i ∈ H, residual o e i) ≠ 0 := by
  obtain ⟨any,away,notOne⟩ := mem_paid.mp hh
  let T := H.filter (fun i => i ≠ e)
  have hit : T.Nonempty := by
    by_contra none
    have eq (i : ι) (hi : i ∈ H) : i = e :=
      Classical.byContradiction fun he => none ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    apply notOne
    obtain ⟨j,hj⟩ := any
    have he : e ∈ H := (eq j hj) ▸ hj
    ext i
    rw [Finset.mem_singleton]
    exact ⟨eq i,fun h => h.symm ▸ he⟩
  have mass : (∑ i ∈ H, residual o e i) = ∑ _i ∈ T, (1 : ℂ) := by
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have neq : i ≠ o := fun eq => away (eq ▸ hi)
    simp only [residual,light,ite_eq_right neq,sub_zero]
    by_cases he : i = e <;> simp [he]
  rw [mass,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hit))

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
