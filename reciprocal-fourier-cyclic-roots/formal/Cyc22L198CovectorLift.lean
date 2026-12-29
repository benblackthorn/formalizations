module

public import Cyc22L198CovectorRows
public import Cyc22L198CovectorLiftInterface

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {h : Weight} {i : G} {m n : Mark}
variable {T : Type} [CommRing T]
variable {I : Ideal Ambient} {f : Ambient →+* T}

theorem inverse_unique {a b t : T} (ha : a*t = 1) (hb : b*t = 1) : a = b := by
  calc
    a = a*(b*t) := by rw [hb, mul_one]
    _ = b*(a*t) := mul_left_comm a b t
    _ = b := by rw [ha, mul_one]

theorem move_closure (hf : graphClosure h i m ≤ RingHom.ker f)
    {d : T} (hd : d*f (reciprocal n) = 1) :
    graphClosure h i n ≤ RingHom.ker (scale f d) := by
  let χ := factorAt hf
  let ρ := incMap hf
  obtain ⟨r,hr⟩ := inverse_of_unit (unit_into hf (unit_of_inverse hd))
  have reg (k : ℕ) (x : Window χ) (hx : (ρ (epsVar*gVar))^k*x = 0) : x = 0 := by
    apply keeps_cancel χ ((Ideal.Quotient.mk (graphClosure h i m) (epsVar*gVar))^k)
      (cancel_product k) x
    rw [map_pow]
    exact hx
  have hw := scale_contracted ρ r (included hf) reg hr
  have act : (back χ).comp ρ = f := back_into hf
  have dr : back χ r = d := by
    refine inverse_unique ?_ hd
    have a : back χ (incMap hf (reciprocal n)) = f (reciprocal n) :=
      DFunLike.congr_fun act _
    have b := congrArg (back χ) hr
    rwa [map_mul, a, map_one] at b
  have e : (back χ).comp (scale ρ r) = scale f d := by
    rw [post, act, dr]
  intro u hu
  change scale f d u = 0
  have zero : scale ρ r u = 0 := hw hu
  rw [← e, RingHom.comp_apply, zero, map_zero]

theorem move_special (hf : special h i m ≤ RingHom.ker f)
    {d : T} (hd : d*f (reciprocal n) = 1) :
    special h i n ≤ RingHom.ker (scale f d) := by
  have base : graphClosure h i m ≤ special h i m := le_sup_left
  have eps : Ideal.span ({epsVar} : Set Ambient) ≤ special h i m := le_sup_right
  apply sup_le
  · exact move_closure (le_trans base hf) hd
  apply Ideal.span_le.mpr
  intro v hv
  have a : v = epsVar := hv
  subst v
  change scale f d epsVar = 0
  rw [scale_eps]
  exact hf (eps (Ideal.subset_span (show epsVar ∈ ({epsVar} : Set Ambient) from rfl)))

theorem gauge_one (hf : special h i m ≤ RingHom.ker f) :
    f (reciprocal m) = 1 := by
  have base : graphClosure h i m ≤ special h i m := le_sup_left
  have hx : f (reciprocal m - 1) = 0 :=
    hf (base (in_closure (Ideal.subset_span (Or.inr (Or.inl rfl)))))
  rwa [map_sub, map_one, sub_eq_zero] at hx

end
end RF.CyclicRootRoles.At22.Overlap
