module

public import Cyc22EraseDegreeSpanInterface

public section

/- Work before specialization.  p is used only to test a denominator
   and to read a numerator.  The only cancellation is by the literal
   regular radial element of the moving quotient. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Disjoint time and frequency label sets in the support argument. -/
abbrev Label := @Cyc22.LengthInterface.Nonresonant.Mark

/-- Sum of the coefficients over both copies of the index group. -/
@[expose] def total (t : Label → R) : R := (∑ i : G, t (.inl i)) + ∑ j : G, t (.inr j)

omit [Algebra ℂ R] in
theorem total_mul (a : R) (t : Label → R) :
    total (fun e => a*t e) = a * total t := by
  simp only [total,mul_add,Finset.mul_sum]

theorem total_single (e : Label) (c : ℂ) :
    total (fun f : Label => if f = e then c else 0) = c := by
  rcases e with i | j <;> simp [total]

/-- Leading quotient value after clearing a denominator nonzero at the point. -/
@[expose] def Lead (p : R →ₐ[ℂ] ℂ) (r b : R) (z : ℂ) : Prop :=
  ∃ d n : R, p d ≠ 0 ∧ d*b = r*n ∧ p n = p d*z

variable {p : R →ₐ[ℂ] ℂ} {r b b' : R} {z z' : ℂ}

theorem Lead.zero (p : R →ₐ[ℂ] ℂ) (r : R) : Lead p r 0 0 := by
  refine ⟨1,0,?_,?_,?_⟩ <;> simp

theorem Lead.add (u : Lead p r b z) (v : Lead p r b' z') :
    Lead p r (b+b') (z+z') := by
  obtain ⟨d,n,nd,hd,hn⟩ := u
  obtain ⟨e,m,ne,he,hm⟩ := v
  refine ⟨d*e,e*n+d*m,?_,?_,?_⟩
  · rw [map_mul]
    exact mul_ne_zero nd ne
  · calc
      _ = e*(d*b) + d*(e*b') := by ring
      _ = _ := by rw [hd,he]; ring
  · simp only [map_add,map_mul,hn,hm]
    ring

theorem Lead.sum (s : Finset G) (f : G → R) (a : G → ℂ)
    (u : ∀ i, Lead p r (f i) (a i)) :
    Lead p r (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact Lead.zero p r
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (u i).add ih

theorem Lead.both (f : Label → R) (a : Label → ℂ)
    (u : ∀ e, Lead p r (f e) (a e)) : Lead p r (total f) (total a) :=
  (Lead.sum Finset.univ (fun i => f (.inl i)) (fun i => a (.inl i))
      (fun i => u (.inl i))).add
    (Lead.sum Finset.univ (fun j => f (.inr j)) (fun j => a (.inr j))
      (fun j => u (.inr j)))

theorem Lead.cancel (u : Lead p r b z) (reg : ∀ t, r*t = 0 → t = 0)
    (eq : b = 0) : z = 0 := by
  obtain ⟨d,n,nd,hd,hn⟩ := u
  have nz := reg n (by rw [← hd,eq,mul_zero])
  rw [nz,map_zero] at hn
  exact (mul_eq_zero.mp hn.symm).resolve_left nd

theorem scalar_read (p : R →ₐ[ℂ] ℂ) (z : ℂ) : p (algebraMap ℂ R z) = z :=
  p.commutes z

theorem light_term {x y a : R} (nx : p x ≠ 0) (row : x*y = r*a) :
    Lead p r (algebraMap ℂ R (p x) * y) (p a) := by
  refine ⟨x,algebraMap ℂ R (p x) * a,nx,?_,?_⟩
  · rw [mul_left_comm,row,mul_left_comm]
  · rw [map_mul,scalar_read]

theorem suppressed {x y a t v : R} (nx : p x ≠ 0) (row : x*y = r*a)
    (ht : p t = 0) : Lead p r (t*(v*y)) 0 := by
  refine ⟨x,t*(v*a),nx,?_,?_⟩
  · calc
      _ = (t*v)*(x*y) := by ring
      _ = _ := by rw [row]; ring
  · rw [map_mul,ht,zero_mul,mul_zero]

theorem isolated {x y a : R} (row : x*y = r*a) (v : ℂ) :
    Lead p r (x*(algebraMap ℂ R v * y)) (v*p a) := by
  refine ⟨1,algebraMap ℂ R v * a,by simp,?_,?_⟩
  · rw [one_mul,mul_left_comm,row,mul_left_comm]
  · rw [map_one,one_mul,map_mul,scalar_read]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support
end
