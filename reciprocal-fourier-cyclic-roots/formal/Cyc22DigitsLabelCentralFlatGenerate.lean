module

public import Cyc22DigitsLabelCentralFlatTwin
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_zero alternatives sign_iff entry)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {h a y z : F} {u v : ℂ}

theorem target_negative (p : Transversal C D h a) (M : Signal) {r : F} (hr : r ∈ D) :
    target a h M r = M r := by
  have hn : r ≠ h := fun e => Finset.disjoint_left.mp p.disjoint p.central (e ▸ hr)
  have he := (sign_iff (sub_ne_zero.mpr hn) p.paint.unit).mpr ((p.negative r).mp hr)
  rw [target,ite_eq_right hn,sub_zero,he]
  rcases alternatives p.paint.unit with hx|hx <;> rw [hx] <;> ring

theorem target_positive (p : Transversal C D h a) (M : Signal) {r : F} (hr : r ∈ C) :
    target a h M r = -M r := by
  by_cases hn : r = h
  · rw [hn,target,sub_self,sign_zero,mul_zero,zero_mul,ite_eq_left rfl,zero_sub]
  have he : sign (r-h) ≠ sign a := by
    intro eq
    exact Finset.disjoint_left.mp p.disjoint hr ((p.negative r).mpr
      ((sign_iff (sub_ne_zero.mpr hn) p.paint.unit).mp eq))
  have ht : sign a * sign (r-h) = -1 := by
    rcases alternatives p.paint.unit with hx|hx <;>
      rcases alternatives (sub_ne_zero.mpr hn) with hy|hy <;>
      simp only [hx,hy] at he ⊢ <;> simp_all
  rw [target,ite_eq_right hn,sub_zero,ht,neg_one_mul]

theorem twin_support (q : C22ProjectiveRoot) (h y z : F) (u v : ℂ) :
    Within {y,z} (synth q (twin q h y z u v)) := by
  intro x hx
  by_contra hn
  have h₁ : y ≠ x := fun e => hn (Finset.mem_insert.mpr (.inl e.symm))
  have h₂ : z ≠ x := fun e => hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e.symm)))
  apply mul_ne_zero hx (capWave_ne q (h*x))
  rw [twin_signal,ite_eq_right h₁,ite_eq_right h₂,zero_mul,zero_mul,zero_add]

theorem twin_active (q : C22ProjectiveRoot) (h : F) (hyz : y ≠ z) (hn : ¬(u = 0 ∧ v = 0)) :
    synth q (twin q h y z u v) ≠ 0 := by
  intro hz
  have h₁ := twin_signal q h y y z u v
  have h₂ := twin_signal q h z y z u v
  rw [hz,Pi.zero_apply,zero_mul,ite_eq_left rfl,ite_eq_right hyz.symm,zero_mul,add_zero] at h₁
  rw [hz,Pi.zero_apply,zero_mul,ite_eq_right hyz,ite_eq_left rfl,zero_mul,zero_add] at h₂
  have h₀ : (11 : ℂ) ≠ 0 := by norm_num
  exact hn ⟨(mul_eq_zero.mp h₁.symm).resolve_left h₀,(mul_eq_zero.mp h₂.symm).resolve_left h₀⟩

/-- These are full inverse transforms, not arbitrary vectors
agreeing only at the two omitted sites. -/
theorem generate (p : Transversal C D h a) (hyz : y ≠ z) (hn : ¬(u = 0 ∧ v = 0))
    (he : ∀ x ∈ Xᶜ, entry q a x y*u + entry q a x z*v = 0) :
    ChannelsAt q X {y,z} C D
      (synth q (target a h (twin q h y z u v))) (synth q (twin q h y z u v)) := by
  refine ⟨?_,twin_support _ _ _ _ _ _,?_,?_,fun e => twin_active q h hyz hn e.2⟩
  · intro x hx
    by_contra hm
    exact mul_ne_zero hx (capWave_ne q (h*x))
      ((target_signal q h x y z u v a).trans (he x (Finset.mem_compl.mpr hm)))
  · intro r hr
    rw [ft_add,Pi.add_apply,ft_synth,ft_synth,target_positive p _ hr,mul_neg,neg_add_cancel]
  · intro r hr
    rw [ft_sub,Pi.sub_apply,ft_synth,ft_synth,target_negative p _ hr,sub_self]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
