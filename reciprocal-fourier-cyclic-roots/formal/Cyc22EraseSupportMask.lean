module

public import Cyc22EraseSupportLead

public section

/- Time and frequency are separate copies of the original G.
   A coloop would have a test vector supported on just that label
   when read on the zero mask. The test has no restriction off it. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Time cost one and frequency cost minus one. -/
@[expose] def cost : Label → ℂ
  | .inl _ => 1
  | .inr _ => -1

theorem cost_ne (e : Label) : cost e ≠ 0 := by
  rcases e with i | j <;> simp [cost]

/-- Time labels with zero observed value. -/
@[expose] def timeZeros (z : Label → ℂ) : Finset G :=
  Finset.univ.filter (fun i => z (.inl i) = 0)

/-- Frequency labels with zero observed value. -/
@[expose] def frequencyZeros (z : Label → ℂ) : Finset G :=
  Finset.univ.filter (fun j => z (.inr j) = 0)

/-- Equal zero counts with each vanishing condition implied by the others. -/
@[expose] def Law (M : (G → ℂ) → Label → ℂ) (x : G → ℂ) : Prop :=
  (timeZeros (M x)).card = (frequencyZeros (M x)).card ∧
  ∀ e, M x e = 0 → ∀ v : G → ℂ,
    (∀ f, M x f = 0 → f ≠ e → M v f = 0) → M v e = 0

theorem count_zeros (z : Label → ℂ)
    (light : total (fun e => if z e = 0 then 0 else cost e) = 0) :
    (timeZeros z).card = (frequencyZeros z).card := by
  have full : total cost = 0 := by simp [total,cost]
  have bitsum (e : Label) :
      (if z e = 0 then cost e else 0) =
        cost e - (if z e = 0 then 0 else cost e) := by
    by_cases h : z e = 0 <;> simp [h]
  have heavy : total (fun e => if z e = 0 then cost e else 0) = 0 := by
    calc
      _ = total cost - total (fun e => if z e = 0 then 0 else cost e) := by
        simp only [total,bitsum,Finset.sum_sub_distrib]
        ring
      _ = 0 := by rw [full,light,sub_self]
  have h : ((timeZeros z).card : ℂ) - ((frequencyZeros z).card : ℂ) = 0 := by
    calc
      _ = (∑ _i ∈ timeZeros z, (1 : ℂ)) +
          (∑ _j ∈ frequencyZeros z, (-1 : ℂ)) := by simp [sub_eq_add_neg]
      _ = total (fun e => if z e = 0 then cost e else 0) := by
        simp only [total,timeZeros,frequencyZeros,Finset.sum_filter,cost]
      _ = 0 := heavy
  exact_mod_cast (sub_eq_zero.mp h)

theorem laws (p : R →ₐ[ℂ] ℂ) (r : R) (reg : ∀ t, r*t = 0 → t = 0)
    (X Y W : Label → R) (rows : ∀ e, X e * Y e = r * W e)
    (sign : ∀ e, p (W e) = cost e)
    (M : (G → ℂ) → Label → ℂ) (x : G → ℂ)
    (read : ∀ e, p (X e) = M x e)
    (test : ∀ v, total (fun f => algebraMap ℂ R (M v f) * Y f) = 0) :
    Law M x := by
  constructor
  · apply count_zeros
    have step (e : Label) :
        Lead p r (algebraMap ℂ R (M x e) * Y e)
          (if M x e = 0 then 0 else cost e) := by
      by_cases h : M x e = 0
      · rw [ite_eq_left h,h,map_zero,zero_mul]
        exact Lead.zero p r
      · have n : p (X e) ≠ 0 := by rw [read]; exact h
        rw [ite_eq_right h,← read e,← sign e]
        exact light_term n (rows e)
    exact (Lead.both _ _ step).cancel reg (test x)
  · intro e he v rest
    have pe : p (X e) = 0 := (read e).trans he
    have step (f : Label) :
        Lead p r (X e * (algebraMap ℂ R (M v f) * Y f))
          (if f = e then M v e * cost e else 0) := by
      by_cases fe : f = e
      · subst f
        rw [ite_eq_left rfl,← sign e]
        exact isolated (rows e) (M v e)
      · rw [ite_eq_right fe]
        by_cases hf : M x f = 0
        · rw [rest f hf fe,map_zero,zero_mul,mul_zero]
          exact Lead.zero p r
        · have n : p (X f) ≠ 0 := by rw [read]; exact hf
          exact suppressed n (rows f) pe
    have vanish : total (fun f => X e * (algebraMap ℂ R (M v f) * Y f)) = 0 := by
      rw [total_mul,test,mul_zero]
    have z := (Lead.both _ _ step).cancel reg vanish
    rw [total_single] at z
    exact (mul_eq_zero.mp z).resolve_right (cost_ne e)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support
end
