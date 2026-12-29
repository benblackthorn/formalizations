module

public import RFT21ModuleClearInterface
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

public section

/- Lower one Nakayama scalar and all transition coefficients in
   a single batch, including the case of an empty transition matrix. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]

theorem realized (s : A) (a : A) (x : B) (p : Polynomial ℂ)
    (he : a = aeval s p) : action s B p * x = a • x := by
  rw [action,aeval_algHom_apply,← he,Algebra.smul_def]; rfl

variable {s d : A} {c : ℂ} {v : I → B}

theorem Frame.transition (h : Frame s c v)
    (fg : Module.Finite A B) (hc : Clears s d)
    (value : A →ₐ[ℂ] ℂ) (hs : value s = c) (hd : value d ≠ 0) (w : J → B) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ M : J → I → Polynomial ℂ,
      ∀ j, action s B p * w j = ∑ i, action s B (M j i) * v i := by
  obtain ⟨r,hr,cover⟩ := h.determinant fg
  have scalar : value r = 1 := by
    obtain ⟨a,ha⟩ := multiple (gap s c) (r-1) hr
    have e := congrArg value ha
    have z : value (gap s c) = 0 := by
      rw [gap,map_sub,value.commutes,hs]
      exact sub_self c
    rw [map_sub,map_one,map_mul,z,zero_mul,sub_eq_zero] at e
    exact e
  let m : J → I → A := fun j => Classical.choose (cover (w j))
  have rel (j : J) : r • w j = ∑ i, m j i • v i := Classical.choose_spec (cover (w j))
  let batch : Unit ⊕ (J × I) → A := Sum.elim (fun _ => r) (fun k => m k.1 k.2)
  obtain ⟨n,P,hP⟩ := hc.list batch
  let p := P (.inl ())
  let M : J → I → Polynomial ℂ := fun j i => P (.inr (j,i))
  have hp : d^n * r = aeval s p := hP (.inl ())
  have hm (j : J) (i : I) : d^n * m j i = aeval s (M j i) := hP (.inr (j,i))
  refine ⟨p,?_,M,?_⟩
  · intro bad
    have e := congrArg value hp
    rw [bad,map_zero,map_zero,map_mul,map_pow,scalar,mul_one] at e
    exact pow_ne_zero n hd e
  · intro j
    calc
      _ = (d^n * r) • w j := realized s _ _ p hp
      _ = d^n • (r • w j) := mul_smul _ _ _
      _ = ∑ i, d^n • (m j i • v i) := by rw [rel,Finset.smul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_smul]
        exact (realized s _ _ _ (hm j i)).symm

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
