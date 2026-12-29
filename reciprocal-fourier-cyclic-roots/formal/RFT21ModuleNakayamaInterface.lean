module

public import RFT21ModuleIndependentInterface
public import RFT21KoszulEnlargeInterface
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.Pointwise

public section

/- The determinant trick is applied over A, not over ℂ[T].
   In particular B need not be finite over the polynomial ring. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]
open scoped Pointwise

/-- Submodule of finite linear combinations over the base algebra. -/
@[expose] def combinations (A : Type) [CommRing A] [Algebra A B] (v : I → B) : Submodule A B where
  carrier := {x | ∃ a : I → A, (∑ i, (a i) • v i) = x}
  zero_mem' := ⟨fun _ => 0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨fun i => a i + b i,by simp only [add_smul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a x ⟨b,rfl⟩
    exact ⟨fun i => a * b i,by simp only [mul_smul,Finset.smul_sum]⟩

theorem multiple {R : Type} [CommRing R] (x y : R) (h : y ∈ Ideal.span {x}) :
    ∃ t, y = x*t := by
  have le : Ideal.span {x} ≤ Koszul.enlarge ⊥ x := by
    apply Ideal.span_le.mpr
    intro z hz
    have e : z = x := hz
    refine ⟨1,?_⟩
    rw [e,mul_one,sub_self]
    exact (⊥ : Ideal R).zero_mem
  obtain ⟨t,ht⟩ := le h
  exact ⟨t,sub_eq_zero.mp (by simpa using ht)⟩

variable {s : A} {c : ℂ} {v : I → B}

theorem Frame.cover (h : Frame s c v) :
    (⊤ : Submodule A B) ≤ combinations A v ⊔
      (Ideal.span {gap s c}) • (⊤ : Submodule A B) := by
  intro y _
  obtain ⟨a,ha⟩ := h.spans y
  let z : B := ∑ i, (algebraMap ℂ A (a i)) • v i
  have hz : z ∈ combinations A v := ⟨fun i => algebraMap ℂ A (a i),rfl⟩
  have eq : read s c B z = read s c B y := by
    have tower (u : ℂ) : algebraMap A B (algebraMap ℂ A u) = algebraMap ℂ B u :=
      (IsScalarTower.algebraMap_apply ℂ A B u).symm
    simpa only [z,Algebra.smul_def,tower,map_sum,map_mul,(read s c B).commutes] using ha
  have rem : y-z ∈ cut s c B := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change read s c B (y-z) = 0
    rw [map_sub,eq,sub_self]
  obtain ⟨u,hu⟩ := multiple (algebraMap A B (gap s c)) _ rem
  have member : gap s c ∈ Ideal.span {gap s c} :=
    Ideal.subset_span (show gap s c ∈ ({gap s c} : Set A) from rfl)
  have in_right : y-z ∈ (Ideal.span {gap s c}) • (⊤ : Submodule A B) := by
    rw [hu,← Algebra.smul_def]
    exact Submodule.smul_mem_smul member (show u ∈ (⊤ : Submodule A B) from trivial)
  let W := combinations A v ⊔ (Ideal.span {gap s c}) • (⊤ : Submodule A B)
  have l : combinations A v ≤ W := le_sup_left
  have r : (Ideal.span {gap s c}) • (⊤ : Submodule A B) ≤ W := le_sup_right
  have sum := W.add_mem (r in_right) (l hz)
  rwa [sub_add_cancel] at sum

theorem Frame.determinant (h : Frame s c v) (finite : Module.Finite A B) :
    ∃ d : A, d-1 ∈ Ideal.span {gap s c} ∧
      ∀ y : B, ∃ a : I → A, d • y = ∑ i, a i • v i := by
  have fg : (⊤ : Submodule A B).FG := by
    cases finite
    assumption
  obtain ⟨d,hd,ws⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    fg le_rfl h.cover
  refine ⟨d,hd,?_⟩
  intro y
  have w : d • y ∈ combinations A v := ws
    (Submodule.smul_mem_pointwise_smul y d (⊤ : Submodule A B) (by trivial))
  obtain ⟨a,ha⟩ := w
  exact ⟨a,ha.symm⟩

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
