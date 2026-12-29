module

import Cyc22ProductEvaluate
public import Cyc22EraseSegreVisible

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {X D T : G → R}

/-- The derivative slot is indexed by Off, not all of G. -/
structure Rows (q : ℂ) (X D T : G → R) : Prop where
  gauge : X 0 = 1
  time : ∀ i, X i * D i = 1
  freq : ∀ j, fwd q X j * T j = 1
  diff : ∀ i : Off, D i.val = dual q T i.val

theorem Rows.anchor (a : Rows q X D T) : D 0 = 1 := by
  have h := a.time 0
  rwa [a.gauge,one_mul] at h

theorem Rows.every (a : Rows q X D T) (i : G) : D i = dual q T i := by
  by_cases hi : i = 0
  · subst i
    have pair : (∑ l, X l * dual q T l) = ∑ j, fwd q X j * T j := by
      simp only [dual,fwd,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    have total : (∑ l, X l * (D l - dual q T l)) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,pair,a.time,a.freq,sub_self]
    rw [Finset.sum_eq_single (0 : G)] at total
    · rw [a.gauge,one_mul] at total
      exact sub_eq_zero.mp total
    · intro l _ hl
      rw [show D l = dual q T l from a.diff ⟨l,hl⟩,sub_self,mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · exact a.diff ⟨i,hi⟩

theorem map_c (e : ChartPoly ℂ →ₐ[ℂ] R) (a : ℂ) :
    e (MvPolynomial.C a) = algebraMap ℂ R a := e.commutes a

theorem fourier_image (e : ChartPoly ℂ →ₐ[ℂ] R) (q : ℂ) (j : G) :
    e (fourier q j) = fwd q (fun i => e (x i)) j := by
  simp only [fourier,fwd,phase,Cyc22.LengthInterface.coeff,map_sum,map_mul,map_c]

theorem derivative (e : ChartPoly ℂ →ₐ[ℂ] R) (q : ℂ) (i : Off) :
    e (chartRel q central (.inr (.inr (.inr i)))) =
      dual q (fun j => e (ty j)) i.val - e (dx i.val) := by
  simp only [chartRel,central,Sum.elim,one_mul,
    map_add,map_sum,map_mul,map_c,map_neg,map_one,neg_mul,dual,phase,Cyc22.LengthInterface.coeff]
  ring

theorem rows_iff (e : ChartPoly ℂ →ₐ[ℂ] R) (q : ℂ) :
    (∀ a, e (chartRel q central a) = 0) ↔
    Rows q (fun i => e (x i)) (fun i => e (dx i)) (fun j => e (ty j)) := by
  constructor
  · intro h
    constructor
    · simpa only [chartRel,map_sub,map_one,sub_eq_zero] using h (.inl ())
    · intro i
      simpa only [chartRel,map_sub,map_mul,map_one,sub_eq_zero] using h (.inr (.inl i))
    · intro j
      simpa only [chartRel,map_sub,map_mul,map_one,sub_eq_zero,fourier_image] using
        h (.inr (.inr (.inl j)))
    · intro i
      have eqn := h (.inr (.inr (.inr i)))
      rw [derivative] at eqn
      exact (sub_eq_zero.mp eqn).symm
  · intro a t
    rcases t with u | i | j | l
    · rw [chartRel,map_sub,map_one,sub_eq_zero]
      exact a.gauge
    · rw [chartRel,map_sub,map_mul,map_one,sub_eq_zero]
      exact a.time i
    · rw [chartRel,map_sub,map_mul,map_one,fourier_image,sub_eq_zero]
      exact a.freq j
    · rw [derivative,sub_eq_zero]
      exact (a.diff l).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
