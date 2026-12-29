module

public import Order25OrbitAffineInterpolation
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- A normalized order-five row and its difference from the identity
   cannot both permute unless that row is linear. No phase catalogue. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- A surjection of a finite set onto itself gives a permutation by choosing inverse images. -/
@[expose]
noncomputable def relabel {I : Type} [Fintype I] (f : I → I)
    (h : Function.Surjective f) : Equiv.Perm I where
  toFun := f
  invFun x := Classical.choose (h x)
  left_inv x := (Finite.injective_iff_surjective.mpr h) (Classical.choose_spec (h (f x)))
  right_inv x := Classical.choose_spec (h x)

private def twiceMap : Equiv.Perm Five where
  toFun x := 2*x
  invFun x := 3*x
  left_inv := (show ∀ x : Five, 3*(2*x)=x by decide)
  right_inv := (show ∀ x : Five, 2*(3*x)=x by decide)

theorem moment_zero :
    (∑ x : Five, x) = 0 ∧ (∑ x : Five, x^2) = 0 := by
  have a : 2*(∑ x : Five, x) = ∑ x : Five, x := by
    rw [Finset.mul_sum]
    exact Equiv.sum_comp twiceMap (fun x => x)
  have b : 2^2*(∑ x : Five, x^2) = ∑ x : Five, x^2 := by
    rw [Finset.mul_sum]
    simp only [← mul_pow]
    exact Equiv.sum_comp twiceMap (fun x => x^2)
  exact ⟨(show ∀ u : Five, 2*u=u → u=0 by decide) _ a,
    (show ∀ u : Five, 2^2*u=u → u=0 by decide) _ b⟩

theorem vanish_top (f : Lane) (hf : Function.Surjective f)
    (hd : Function.Surjective (fun x => f x - x)) :
    (fit f).2.1 = 0 ∧ (fit f).2.2 = 0 := by
  have s : (∑ x : Five, f x) = 0 :=
    (Equiv.sum_comp (relabel f hf) (fun x => x)).trans moment_zero.1
  have sf : (∑ x : Five, (f x)^2) = 0 :=
    (Equiv.sum_comp (relabel f hf) (fun x => x^2)).trans moment_zero.2
  have sd : (∑ x : Five, (f x-x)^2) = 0 :=
    (Equiv.sum_comp (relabel (fun x => f x-x) hd) (fun x => x^2)).trans moment_zero.2
  have m : 2*(∑ x : Five, f x*x) = 0 := by
    calc
      _ = (∑ x : Five, (f x)^2) + (∑ x : Five, x^2) - (∑ x : Five, (f x-x)^2) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = _ := by rw [sf,sd,moment_zero.2]; ring
  constructor
  · calc
      _ = 2*(2*(∑ x : Five, f x*x)) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        change (∑ x : Five, f x*(4*x)) = _
        exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = 0 := by rw [m,mul_zero]
  · change (∑ x : Five, -f x) = 0
    rw [Finset.sum_neg_distrib,s,neg_zero]

theorem linear_five (f : Lane) (h0 : f 0 = 0)
    (hf : Function.Surjective f) (hd : Function.Surjective (fun x => f x-x))
    (x : Five) : f x = f 1*x := by
  obtain ⟨h3,h4⟩ := vanish_top f hf hd
  have hc : constantOf f = 0 := by
    simpa [poly,h0] using (interpolate f 0).symm
  have form (t : Five) : f t = linearOf f*t + (fit f).1*t^2 := by
    have ht := interpolate f t
    simpa only [hc,poly,h3,h4,zero_mul,add_zero,zero_add] using ht
  have h2 : (fit f).1=0 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,e⟩ := (show ∀ a b : Five, b≠0 → ∃ v : Five,
      a*v+b*v^2=a*(v+1)+b*(v+1)^2 by decide) (linearOf f) (fit f).1 bad
    have eq : f v = f (v+1) := (form v).trans (e.trans (form (v+1)).symm)
    exact (show ∀ v : Five, v ≠ v+1 by decide) v
      (Finite.injective_iff_surjective.mpr hf eq)
  rw [form x,form 1,h2]
  ring

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
