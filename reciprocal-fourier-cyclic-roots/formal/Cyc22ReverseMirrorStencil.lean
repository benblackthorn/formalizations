module

public import Cyc22ReverseMirrorBranch
public import Cyc22RestLabels

/-! An unordered endpoint pair constructs every sign-invariant affine pattern. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open scoped Classical
open TwoDouble.Seed

attribute [local instance] primeFact

/-- Affine copies of the pattern normalized by pairs of distinct positions. -/
@[expose] noncomputable def stencil (H S : Keys) : Keys :=
  Finset.univ.filter fun z =>
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ∃ t ∈ S, x+y+(x-y)*t = 2*z

theorem ends (a b : F) : copy a b tips = {a+b,a-b} := by
  simp [copy,tips,SixField.normD,sub_eq_add_neg]

theorem stencil_copy {a b : F} {S : Keys} (hb : b ≠ 0) (hs : ∀ t ∈ S, -t ∈ S) :
    stencil (copy a b tips) S = copy a b S := by
  have ht : (2 : F) ≠ 0 := by decide
  have hd : a+b ≠ a-b := by
    intro h
    apply mul_ne_zero ht hb
    linear_combination h
  rw [ends]
  ext z
  simp only [stencil,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,t,ht',h⟩
    apply Finset.mem_image.mpr
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨t,ht',by apply mul_left_cancel₀ ht; linear_combination h⟩
    · exact ⟨-t,hs t ht',by apply mul_left_cancel₀ ht; linear_combination h⟩
    exact (hxy rfl).elim
  intro h
  obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp h
  exact ⟨a+b,Or.inl rfl,a-b,Or.inr rfl,hd,t,ht',by ring⟩

theorem pull_injective (a : F) {b : F} (hb : b ≠ 0) :
    Function.Injective (pulled a b) := by
  intro X Y h
  exact (restore a X hb).symm.trans ((congrArg (copy a b) h).trans (restore a Y hb))

theorem pull_copy_id (a : F) {b : F} (hb : b ≠ 0) (S : Keys) :
    pulled a b (copy a b S) = S := by
  ext x
  simp only [pulled,Finset.mem_filter,Finset.mem_univ,true_and,copy_mem a hb]

theorem pull_stencil {a b : F} {H S : Keys} (hb : b ≠ 0)
    (h : pulled a b H = tips) (hs : ∀ t ∈ S, -t ∈ S) :
    pulled a b (stencil H S) = S := by
  have hh : H = copy a b tips := by rw [← h]; exact (restore a H hb).symm
  rw [hh,stencil_copy hb hs,pull_copy_id a hb]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
