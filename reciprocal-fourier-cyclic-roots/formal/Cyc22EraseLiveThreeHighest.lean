module

public import Cyc22EraseLiveThreeEighth

public section

/- At zero slope the only surviving part of the eighth moment is the
   leading quadratic coefficient. Interpolate at the literal three keys. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Combination of complete homogeneous quadratics and the product of triad sums. -/
@[expose] def principal (t s : Triad) : Axis := -3 * (h2 t + h2 s) + 4 * mass t * mass s

theorem quadratic (p r : Dyad) (t s : Triad) :
    ∃ b c : Axis, ∀ x, bracket p r t s x = principal t s*x^2 + b*x + c := by
  let b := -3 * ((p.1+p.2)*(h2 t+2*e2 t) + (r.1+r.2)*(h2 s+2*e2 s)) +
    4*(p.1+p.2+r.1+r.2)*mass t*mass s
  refine ⟨b,bracket p r t s 0,?_⟩
  intro x
  have line (u : Dyad) (v : Triad) :
      low5 u v x = h2 v*x^2 + (u.1+u.2)*(h2 v+2*e2 v)*x + low5 u v 0 := by
    unfold low5
    have a : h2 (x,u.1,u.2) = x^2 + (u.1+u.2)*x + h2 (0,u.1,u.2) := by
      simp only [h2,e2,mass]
      ring
    have d : e2 (x,u.1,u.2) = (u.1+u.2)*x + e2 (0,u.1,u.2) := by
      simp only [e2]
      ring
    rw [a,d]
    ring
  unfold bracket principal
  rw [line p t,line r s]
  unfold b
  ring

variable {p r : Dyad} {t s : Triad} {M : Finset Axis}

theorem interpolate (mp : Disjoint (Triple.pair p) M)
    (mr : Disjoint (Triple.pair r) M) (size : M.card = 3)
    (zero : rho p r M = 0) (first : slope p r M = 0)
    (eq : (∑ x ∈ M, prod p x * prod r x * bracket p r t s x) = 0) :
    principal t s = 0 := by
  obtain ⟨d,sep,addr⟩ := picked_three M size
  obtain ⟨b,c,form⟩ := quadratic p r t s
  let b' := b + principal t s * (d.2.1+d.2.2)
  let c' := c - principal t s * d.2.1*d.2.2
  let w := fun x => prod p x * prod r x
  have e : (∑ x ∈ M, w x * (principal t s * (x-d.2.1) * (x-d.2.2))) = 0 := by
    calc
      _ = (∑ x ∈ M, prod p x * prod r x * bracket p r t s x) -
          (b' * slope p r M + c' * rho p r M) := by
        rw [slope,rho,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [form]
        unfold w b' c'
        ring
      _ = _ := by rw [eq,first,zero]; ring
  have f : d.1 ∈ M := by rw [addr]; simp [Triple.triple]
  have a := pair_nonzero (x := d.1) (p := p) (fun bad => Finset.disjoint_left.mp mp bad f)
  have l := pair_nonzero (x := d.1) (p := r) (fun bad => Finset.disjoint_left.mp mr bad f)
  rw [Finset.sum_eq_single d.1] at e
  · by_contra n
    exact mul_ne_zero (mul_ne_zero a l)
      (mul_ne_zero (mul_ne_zero n (sub_ne_zero.mpr sep.1)) (sub_ne_zero.mpr sep.2.1)) e
  · intro x hx ne
    rw [addr] at hx
    simp only [Triple.triple,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h
    · exact (ne h).elim
    · rw [h,sub_self,mul_zero,zero_mul,mul_zero]
    · rw [h,sub_self,mul_zero,mul_zero]
  · exact fun bad => (bad f).elim

theorem forced (h : flat (stroke p r t s M))
    (np : p.1 ≠ p.2) (nr : r.1 ≠ r.2) (st : Separate t) (ss : Separate s)
    (mp : Disjoint (Triple.pair p) M) (mr : Disjoint (Triple.pair r) M)
    (size : M.card = 2 ∨ M.card = 3) (ne : mass t ≠ mass s) :
    principal t s = 0 := by
  have z := constant h np nr st ss
  have u := (linear h np nr st ss).resolve_right ne
  rcases size with i|i
  · exact (tilt mp mr i z u).elim
  exact interpolate mp mr i z u (offset h np nr st ss)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
