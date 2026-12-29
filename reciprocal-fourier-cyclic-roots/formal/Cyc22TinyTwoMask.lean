module

public import Cyc22TinyTwoMode

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {K : Type} [Field K] {p : F → Bool} {x y : F}

private theorem frobenius (P : Place K) (f : F → K) (S : Finset F) :
    (∑ j ∈ S, f j)^2 = ∑ j ∈ S, (f j)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S h ih =>
    have sq (u v : K) : (u+v)^2 = u^2+v^2 := by
      calc
        _ = u^2+v^2+2*u*v := by ring
        _ = _ := by rw [P.two,zero_mul,zero_mul,add_zero]
    rw [Finset.sum_insert h,Finset.sum_insert h,sq,ih]

theorem double_value (P : Place K) (p : F → Bool) (x : F) :
    value P.z p (2*x) = (value P.z p x)^2 := by
  unfold value
  rw [frobenius P]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases u : p j <;> simp [two_mul,add_mul,P.plus,pow_two]

theorem all_scales (P : Place K) (eq : value P.z p x = value P.z p y) (t : F) :
    value P.z p (t*x) = value P.z p (t*y) := by
  have orbit (n : ℕ) : value P.z p (2^n*x) = value P.z p (2^n*y) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using eq
    | succ n ih =>
      rw [pow_succ',mul_assoc,mul_assoc,double_value P,double_value P,ih]
  have full : ∀ t : F, t = 0 ∨ ∃ i : Fin 10, (2 : F)^i.val = t := by decide
  rcases full t with rfl | ⟨i,rfl⟩
  · simp
  · exact orbit i.val

/-- Permutation of residues by multiplication by a nonzero scalar. -/
@[expose] def stretch (x : F) (hx : x ≠ 0) : Equiv.Perm F :=
  ⟨fun j => x*j,fun j => x⁻¹*j,
    fun j => by change x⁻¹*(x*j)=j; rw [← mul_assoc,inv_mul_cancel₀ hx,one_mul],
    fun j => by change x*(x⁻¹*j)=j; rw [← mul_assoc,mul_inv_cancel₀ hx,one_mul]⟩

private def mark (K : Type) [Field K] (p : F → Bool) (x j : F) : K :=
  if p (x⁻¹*j) then 1 else 0

private theorem twirl (w : K) (p : F → Bool) (t : F) (hx : x ≠ 0) :
    transform w (mark K p x) t = value w p (t*x) := by
  unfold transform value
  rw [← Equiv.sum_comp (stretch x hx) (fun j => entry w t j * mark K p x j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change power w (t*(x*j)) * (if p (x⁻¹*(x*j)) then 1 else 0) = _
  rw [← mul_assoc x⁻¹ x,inv_mul_cancel₀ hx,one_mul,← mul_assoc t x]
  cases u : p j <;> simp

/-- Equality in one surviving binary mode forces equality of actual masks. -/
theorem same_mask (P : Place K) (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : value P.z p x = value P.z p y) (j : F) : p (x*j) = p (y*j) := by
  have same : transform P.z (mark K p x) = transform P.z (mark K p y) := by
    funext t
    rw [twirl P.z p t hx,twirl P.z p t hy]
    exact all_scales P eq t
  have m : mark K p x (x*y*j) = mark K p y (x*y*j) := by
    rw [← P.inverse (mark K p x),← P.inverse (mark K p y),same]
  have ex : x⁻¹*(x*y*j) = y*j := by
    rw [mul_assoc x y,← mul_assoc,inv_mul_cancel₀ hx,one_mul]
  have ey : y⁻¹*(x*y*j) = x*j := by
    rw [mul_comm x y,mul_assoc y x,← mul_assoc,inv_mul_cancel₀ hy,one_mul]
  unfold mark at m
  rw [ex,ey] at m
  cases u : p (x*j) <;> cases v : p (y*j) <;> simp [u,v] at m ⊢

end Cyc22Tiny11.TwoHits
end
