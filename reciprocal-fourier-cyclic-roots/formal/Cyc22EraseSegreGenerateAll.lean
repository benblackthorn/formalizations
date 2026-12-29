module

public import Cyc22EraseSegreInvert

public section

/- The two quotient operations retain nilpotents. Compute an
   actual time-polynomial preimage for every original letter. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

variable {q : ℂ}

/-- Polynomial class obtained by quotient, closure and specialization of the parameter. -/
abbrev takeClass (d : Plane) (q : ℂ) : Words →ₐ[ℂ] d.Special q :=
  (specialize (d.moving q).s).comp ((toClosure (d.family q).g).comp (d.intoRaw q))

theorem classes (d : Plane) (q : ℂ) : Function.Surjective (d.takeClass q) := by
  intro y
  obtain ⟨z,hz⟩ := covers (d.family q).g (repSpecial (d.moving q).s y)
  obtain ⟨P,hP⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (d.relations q) z
  change d.intoRaw q P = z at hP
  refine ⟨P,?_⟩
  change specialize (d.moving q).s (toClosure (d.family q).g (d.intoRaw q P)) = y
  rw [hP,hz,repSpecial_eq]

/-- Polynomial ring in the time entries of the plane. -/
abbrev TimeWords := MvPolynomial (G × G) ℂ

/-- Expression of each special-fibre letter in the time coordinates. -/
@[expose] def express (q : ℂ) : Letter → TimeWords
  | .param => 0
  | .radial => MvPolynomial.X (0,0)
  | .time i j => MvPolynomial.X (i,j)
  | .freq i j => backward q (fun l => MvPolynomial.X (i,l)) j

theorem on_letter (d : Plane) (hq : IsPrimitiveRoot q 22) (a : Letter) :
    segreMap (d.F q) (express q a) = d.takeClass q (MvPolynomial.X a) := by
  have time (i j : G) :
      segreMap (d.F q) (MvPolynomial.X (i,j)) = d.F q i j := by
    simp only [segreMap,MvPolynomial.aeval_X]
  cases a with
  | param =>
    rw [express,map_zero]
    exact (parameter_zero (d.moving q).s).symm
  | radial =>
    rw [express,time]
    exact (d.moving q).equal_diagonal 0
  | time i j =>
    rw [express,time]; rfl
  | freq i j =>
    have read : segreMap (d.F q) ∘ (fun l => (MvPolynomial.X (i,l) : TimeWords)) =
        d.F q i := funext (time i)
    rw [express,map_backward,read,d.freq_read hq]; rfl

theorem generated (d : Plane) (hq : IsPrimitiveRoot q 22) :
    Function.Surjective (segreMap (d.F q)) := by
  intro y
  obtain ⟨P,rfl⟩ := d.classes q y
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap ℂ TimeWords a,?_⟩
    change segreMap (d.F q) (algebraMap ℂ TimeWords a) = d.takeClass q (algebraMap ℂ Words a)
    rw [(segreMap (d.F q)).commutes,(d.takeClass q).commutes]
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
  | mul_X f i hf =>
    obtain ⟨u,hu⟩ := hf
    exact ⟨u * express q i,by rw [map_mul,hu,d.on_letter hq,map_mul]⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
