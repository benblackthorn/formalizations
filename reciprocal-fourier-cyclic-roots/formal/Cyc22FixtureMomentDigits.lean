module

public import Cyc22FixtureMomentFold
public import Cyc22PrimeInterpolation

public section

/- Three ordinary power sums of the folded exponent vector.
No truncated power-series or valuation API is required. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Power monomial weighted by the quadratic vanishing at one and minus one. -/
@[expose]
def mu (j : ℕ) (n : F) : F := (n^2-1)*n^j
/-- Sum of the pole-weighted monomial over the selected residues. -/
@[expose] def total (j : ℕ) (N : Finset F) : F := ∑ n ∈ N, mu j n
/-- Cyclic product of the three pairwise differences. -/
def vand (x y z : F) : F := (x-y)*(y-z)*(z-x)
/-- First complete symmetric sum of the three residues. -/
@[expose]
def h1 (x y z : F) : F := x+y+z
/-- Pairwise product sum of the three moment variables. -/
@[expose]
def e2 (x y z : F) : F := x*y+y*z+z*x
/-- Second complete symmetric sum of the three residues. -/
@[expose]
def h2 (x y z : F) : F := x^2+y^2+z^2+e2 x y z

theorem degree3 (x y z n : F) :
    cycleSum (fun t => t^3) x y z n = (-6*vand x y z)*mu 0 n := by
  unfold cycleSum pair vand mu
  ring

theorem degree4 (x y z n : F) :
    cycleSum (fun t => t^4) x y z n = (-8*vand x y z)*(h1 x y z*mu 1 n) := by
  unfold cycleSum pair vand h1 mu
  ring

theorem degree5 (x y z n : F) :
    cycleSum (fun t => t^5) x y z n =
      (-10*vand x y z)*
        (h2 x y z*mu 2 n + (h2 x y z-2*e2 x y z)*mu 0 n) := by
  unfold cycleSum pair vand h2 e2 mu
  ring

private theorem balance (k : ℕ) (hk : k=3 ∨ k=4 ∨ k=5) :
    (∑ i : D, (i.val:F)^k) + (10:F)^k = 0 := by
  rcases hk with rfl|rfl|rfl <;> decide

variable {K : Type} [Field K] [CharZero K] {W : K}

private theorem digit_sum (hw : IsPrimitiveRoot W 11)
    {δ : F → ℤ} {N : Finset F} {x y z : F}
    (vanish : folded (wave W) δ N x y z = 0)
    (k : ℕ) (hk : k=3 ∨ k=4 ∨ k=5) :
    (∑ n ∈ N, cycleSum (fun t => t^k) x y z n) = 0 := by
  have balanced : (∑ i : D, (i.val:F)^k) + ((10:ℕ):F)^k = 0 := by
    simpa using balance k hk
  have h := transfer hw δ N x y z vanish (fun t => (t:F)^k) balanced
  have reduce : ∀ t : F, (t.val:F) = t := by decide
  simp only [reduce,folded,show (11:F)=0 by decide,zero_mul,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem necessary_digits (hw : IsPrimitiveRoot W 11)
    {δ : F → ℤ} {N : Finset F} {x y z : F}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (vanish : folded (wave W) δ N x y z = 0) :
    total 0 N = 0 ∧ h1 x y z * total 1 N = 0 ∧ h2 x y z * total 2 N = 0 := by
  have nv : vand x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr yz))
      (sub_ne_zero.mpr xz.symm)
  have a := digit_sum hw vanish 3 (Or.inl rfl)
  have b := digit_sum hw vanish 4 (Or.inr (Or.inl rfl))
  have c := digit_sum hw vanish 5 (Or.inr (Or.inr rfl))
  simp only [degree3,← Finset.mul_sum] at a
  simp only [degree4,← Finset.mul_sum] at b
  simp only [degree5,Finset.sum_add_distrib,← Finset.mul_sum] at c
  have m0 : total 0 N = 0 := (mul_eq_zero.mp a).resolve_left
    (mul_ne_zero (by decide : (-6:F)≠0) nv)
  have m1 : h1 x y z * total 1 N = 0 := (mul_eq_zero.mp b).resolve_left
    (mul_ne_zero (by decide : (-8:F)≠0) nv)
  have last : h2 x y z * total 2 N + (h2 x y z-2*e2 x y z) * total 0 N = 0 :=
    (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by decide : (-10:F)≠0) nv)
  rw [m0,mul_zero,add_zero] at last
  exact ⟨m0,m1,last⟩

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
