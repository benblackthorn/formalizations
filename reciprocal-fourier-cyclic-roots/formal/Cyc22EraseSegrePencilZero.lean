module

public import Cyc22EraseSegrePencilLift

public section

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Pencil
open scoped BigOperators Classical
noncomputable section

variable {q : ℂ} {J : Ideal Input}

/- Killing s at the end imposes no extra derivative at zero.
   Every polynomial class is reached, not just its scalar points. -/
theorem critical_surjects (he : ∀ i, equation q i ∈ J) (hp : param ∈ J) :
    ∃ f : Critical q central →ₐ[ℂ] (Input ⧸ J), Function.Surjective f := by
  let e : Input →ₐ[ℂ] (Input ⧸ J) := Ideal.Quotient.mkₐ ℂ J
  let z : Axis → Input ⧸ J := e ∘ MvPolynomial.X
  have e0 : e param = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have r := rows_of_killed q e (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (he i))
  have rows : Rows q (valX z) (valY z) (valT z) := by
    refine ⟨r.gauge,r.time,r.freq,?_⟩
    intro i
    have h := r.diff i
    rw [e0,add_zero,one_mul] at h
    exact h
  obtain ⟨f,hx,hy,ht⟩ := evaluate rows
  have gen (i : Axis) : ∃ y : Critical q central, f y = e (MvPolynomial.X i) := by
    rcases i with u | i | j | l
    · cases u
      exact ⟨0,(map_zero f).trans e0.symm⟩
    · exact ⟨timeX q i,hx i⟩
    · exact ⟨timeD q j,hy j⟩
    · exact ⟨freqT q l,ht l⟩
  refine ⟨f,?_⟩
  intro x
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) J x
  change e P = x at hP
  rw [← hP]
  clear hP x
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap ℂ _ c,?_⟩
    change f (algebraMap ℂ _ c) = e (algebraMap ℂ _ c)
    rw [f.commutes,e.commutes]
  | add P Q left right =>
    obtain ⟨a,ha⟩ := left
    obtain ⟨b,hb⟩ := right
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X P i prev =>
    obtain ⟨a,ha⟩ := prev
    obtain ⟨b,hb⟩ := gen i
    exact ⟨a*b,by rw [map_mul,ha,hb,map_mul]⟩

theorem finite_zero (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (he : ∀ i, equation q i ∈ J) (hp : param ∈ J) :
    Module.Finite ℂ (Input ⧸ J) := by
  let : Module.Finite ℂ (Critical q central) := finite_critical hq rad k₀
  obtain ⟨f,surj⟩ := critical_surjects he hp
  exact Module.Finite.of_surjective f.toLinearMap surj

end
end Plane.Interior.Spread.Pencil
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
