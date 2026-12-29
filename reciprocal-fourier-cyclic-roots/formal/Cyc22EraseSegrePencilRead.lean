module

public import Cyc22EraseSegrePencilGraph

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra ℂ K]
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R]

/-- ProductChart stores the negatives of the time charges and the
    opposites of the frequency charges in this normalization. -/
@[expose] def pencil (s : K) : Weight K := Sum.elim (fun _ => -(1+s)) (fun _ => 1)

omit [Algebra ℂ K] [Algebra ℂ R] in
theorem pencil_c (e : ChartPoly K →ₐ[K] R) (c : K) :
    e (MvPolynomial.C c) = algebraMap K R c := e.commutes c

theorem pencil_fourier
    (cast : ∀ c : ℂ, algebraMap K R (algebraMap ℂ K c) = algebraMap ℂ R c)
    (e : ChartPoly K →ₐ[K] R) (q : ℂ) (j : G) :
    e (fourier (algebraMap ℂ K q) j) = fwd q (fun i => e (x i)) j := by
  simp only [fourier,fwd,phase,Cyc22.LengthInterface.coeff,map_sum,map_mul,pencil_c,map_pow,cast]

theorem pencil_derivative
    (cast : ∀ c : ℂ, algebraMap K R (algebraMap ℂ K c) = algebraMap ℂ R c)
    (e : ChartPoly K →ₐ[K] R) (q : ℂ) (s : K) (i : Off) :
    e (chartRel (algebraMap ℂ K q) (pencil s) (.inr (.inr (.inr i)))) =
      dual q (fun j => e (ty j)) i.val - (1+algebraMap K R s) * e (dx i.val) := by
  simp only [chartRel,pencil,Sum.elim,one_mul,map_add,map_sum,map_mul,
    pencil_c,map_neg,map_one,neg_mul,dual,phase,Cyc22.LengthInterface.coeff,map_pow,cast]
  ring

theorem pencil_rows
    (cast : ∀ c : ℂ, algebraMap K R (algebraMap ℂ K c) = algebraMap ℂ R c)
    (e : ChartPoly K →ₐ[K] R) (q : ℂ) (s : K)
    (dead : ∀ z, e (chartRel (algebraMap ℂ K q) (pencil s) z) = 0) :
    PencilRows q (algebraMap K R s) (fun i => e (x i))
      (fun i => e (dx i)) (fun j => e (ty j)) := by
  constructor
  · simpa only [chartRel,map_sub,map_one,sub_eq_zero] using dead (.inl ())
  · intro i
    simpa only [chartRel,map_sub,map_mul,map_one,sub_eq_zero] using dead (.inr (.inl i))
  · intro j
    simpa only [chartRel,map_sub,map_mul,map_one,sub_eq_zero,pencil_fourier cast] using
      dead (.inr (.inr (.inl j)))
  · intro i
    have h := dead (.inr (.inr (.inr i)))
    rw [pencil_derivative cast] at h
    exact (sub_eq_zero.mp h).symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
