module

public import Cyc22EraseSlopeAdjugate

public section

/- One extra indeterminate, not an inverse slot or a parameter
   of the moving chart. Cancellation occurs in the free algebra. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

namespace Taylor

/-- Polynomial ring enlarged by one auxiliary Taylor variable. -/
abbrev Aux := MvPolynomial (Option Slot) ℂ
/-- Auxiliary indeterminate measuring the displacement in one slot. -/
abbrev T : Aux := MvPolynomial.X none
/-- Embedding of chart polynomials into the ring with an extra variable. -/
abbrev embed : Poly →ₐ[ℂ] Aux :=
  MvPolynomial.aeval (fun j : Slot => MvPolynomial.X (some j))
/-- Evaluation at zero of the auxiliary variable with the original slots fixed. -/
abbrev reset : Aux →ₐ[ℂ] Poly :=
  MvPolynomial.aeval (fun j : Option Slot => match j with
    | none => 0
    | some l => varAt l)
/-- Translation of one slot by the auxiliary indeterminate. -/
abbrev slide (i : Slot) : Poly →ₐ[ℂ] Aux :=
  MvPolynomial.aeval (fun j : Slot =>
    embed (varAt j) + T * embed (if i = j then 1 else 0))

theorem regular_T : T ≠ 0 := by
  let v : Aux →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ : Option Slot => (1 : ℂ))
  have h : v T = 1 := by simp only [v,T,MvPolynomial.aeval_X]
  intro z
  rw [z,map_zero] at h
  exact zero_ne_one h

theorem reset_T : reset T = 0 := by
  simp only [reset,T,MvPolynomial.aeval_X]

theorem section_at (f : Poly) : reset (embed f) = f := by
  induction f using MvPolynomial.induction_on with
  | C b =>
    change reset (embed (algebraMap ℂ Poly b)) = _
    rw [embed.commutes,reset.commutes]
    rfl
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | mul_X u j hu =>
    rw [map_mul,map_mul,hu]
    simp only [embed,reset,MvPolynomial.aeval_X,varAt]

/-- First-order expansion under translation with a remainder divisible by the square. -/
@[expose] def Expansion (i : Slot) (f d : Poly) : Prop :=
  ∃ e : Aux, slide i f = embed f + T * (embed d + T * e)

theorem constant (i : Slot) (b : ℂ) : Expansion i (scalar b) 0 := by
  refine ⟨0,?_⟩
  rw [scalar,(slide i).commutes,embed.commutes,map_zero,mul_zero,add_zero,
    mul_zero,add_zero]

theorem variable_at (i j : Slot) :
    Expansion i (varAt j) (if i = j then 1 else 0) := by
  refine ⟨0,?_⟩
  simp only [slide,varAt,MvPolynomial.aeval_X,mul_zero,add_zero]

variable {i : Slot} {x y u v : Poly}

theorem Expansion.unique (h : Expansion i x u) (k : Expansion i x v) : u = v := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  have e : T * (embed u + T*r) = T * (embed v + T*s) :=
    add_left_cancel (hr.symm.trans hs)
  have a := congrArg reset (mul_left_cancel₀ regular_T e)
  simpa only [map_add,map_mul,reset_T,zero_mul,add_zero,section_at] using a

theorem Expansion.plus (h : Expansion i x u) (k : Expansion i y v) :
    Expansion i (x+y) (u+v) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨r+s,?_⟩
  simp only [map_add,hr,hs]
  ring

theorem Expansion.times (h : Expansion i x u) (k : Expansion i y v) :
    Expansion i (x*y) (u*y+x*v) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨r*embed y+embed x*s+(embed u+T*r)*(embed v+T*s),?_⟩
  simp only [map_mul,map_add,hr,hs]
  ring

theorem exists_coeff (i : Slot) (x : Poly) : ∃ d, Expansion i x d := by
  induction x using MvPolynomial.induction_on with
  | C b => exact ⟨0,constant i b⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨_,hu.plus hv⟩
  | mul_X x j hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨_,hu.times (variable_at i j)⟩

/-- Chosen linear coefficient of the translated polynomial. -/
@[expose] def firstCoeff (i : Slot) (x : Poly) := Classical.choose (exists_coeff i x)

theorem chosen (i : Slot) (x : Poly) : Expansion i x (firstCoeff i x) :=
  Classical.choose_spec (exists_coeff i x)

/-- Linear operator taking the first Taylor coefficient in a selected slot. -/
@[expose] def operatorAt (i : Slot) : Poly →ₗ[ℂ] Poly where
  toFun := firstCoeff i
  map_add' x y := (chosen i (x+y)).unique ((chosen i x).plus (chosen i y))
  map_smul' b x := by
    change firstCoeff i (b • x) = b • firstCoeff i x
    simp only [Algebra.smul_def]
    apply (chosen i (algebraMap ℂ Poly b * x)).unique
    simpa only [zero_mul,zero_add,scalar] using (constant i b).times (chosen i x)

/-- Coordinate partial derivatives obtained from the Taylor expansions. -/
@[expose] def coordinates : Partials where
  dx := operatorAt
  product i x y := (chosen i (x*y)).unique ((chosen i x).times (chosen i y))
  slot i j := (chosen i (varAt j)).unique (variable_at i j)

end Taylor

theorem marked_site (c : Choice q k h w) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (data : radialData q k h w a)
    (b : charge c ≠ 0) : ∃ f : special c →ₐ[ℂ] ℂ, Site c f :=
  Taylor.coordinates.survives c m hq data b

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
