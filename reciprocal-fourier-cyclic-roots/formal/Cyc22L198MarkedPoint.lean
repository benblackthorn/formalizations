module

public import Cyc22L198SpecialTransfer

public section

namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving
  (away Closure toClosure parameterIdeal specialize parameter_zero)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Site Poly varAt relationIdeal intoBefore rho After intoAfter coord base radial)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue (Selects)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

/-- Normalized position and coefficient pair from a point of the patch. -/
@[expose] def markedPair (p : Old c →ₐ[ℂ] ℂ) : Pair :=
  (fun i => (alpha c)⁻¹ * p (residue c (coord c (.time i))),
   Sum.elim (fun i => (beta c)⁻¹ * p (residue c (coord c (.first i))))
     (fun j => (beta c)⁻¹ * p (residue c (coord c (.second j)))))

variable {p : Old c →ₐ[ℂ] ℂ} {e : Old c}

theorem pull_X (site : Site c p) (i : MovingSlot) :
    p (oldImage c (MvPolynomial.X i)) = evaluateAt (markedPair c p) i := by
  change p (residue c (intoAfter c (shrink c (MvPolynomial.X i)))) = _
  rw [pullSlot, map_mul, (intoAfter c).commutes, map_mul, (residue c).commutes,
    map_mul, p.commutes]
  change (factor c (original i))⁻¹ * p (residue c (coord c (original i))) = _
  cases i with
  | none =>
    change _ * p (specialize (base c) (base c)) = 0
    rw [parameter_zero, map_zero, mul_zero]
  | some t =>
    cases t with
    | none =>
      change _ * p (specialize (base c) (radial c)) = 0
      rw [site.markR, mul_zero]
    | some j => rcases j with i | a | b <;> rfl

theorem pull_value (site : Site c p) (u : Ambient) :
    p (oldImage c u) = MvPolynomial.eval (evaluateAt (markedPair c p)) u := by
  have t : p.comp (oldImage c) = MvPolynomial.aeval (evaluateAt (markedPair c p)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact pull_X c site i
  exact (DFunLike.congr_fun t u).trans
    (congrFun (MvPolynomial.aeval_eq_eval (evaluateAt (markedPair c p))) u)

theorem boundary_here (site : Site c p) (sel : Selects (c := c) p e) :
    atBoundary (speed c) c.L (.inl c.I) (markedPair c p) := by
  refine ⟨?_, ?_, ?_⟩
  · change (alpha c)⁻¹ * p (specialize (base c) (coord c (.time c.L))) = 1
    rw [site.markX]
    exact inv_mul_cancel₀ c.nzX
  · change (beta c)⁻¹ * p (specialize (base c) (coord c (.first c.I))) = 1
    rw [site.markD]
    exact inv_mul_cancel₀ c.nzD
  intro u hu
  rw [← pull_value c site]
  exact kill_special c site sel u hu

theorem product_here (site : Site c p) (sel : Selects (c := c) p e) :
    ∃ D : Ambient, MvPolynomial.eval (evaluateAt (markedPair c p)) D = 1 ∧
      D * gVar ∈ specialIdeal c := by
  obtain ⟨D, hD⟩ := old_surj c e
  have hz : p (oldImage c gVar) = 0 := by
    rw [pull_value c site, gVar, MvPolynomial.eval_X]; rfl
  refine ⟨D, ?_, ?_⟩
  · rw [← pull_value c site, hD, sel.1]
  apply old_zero c
  rw [map_mul, hD, sel.2.2, hz, map_zero, mul_zero]

theorem local_here (site : Site c p) (sel : Selects (c := c) p e) :
    localUnitLength (speed c) c.L (.inl c.I) (markedPair c p) := by
  intro f y hy
  let ev := MvPolynomial.eval (evaluateAt (markedPair c p))
  let a : ℂ := ev f / ev y
  have good : ev y ≠ 0 := hy
  have zero : p (oldImage c (f - MvPolynomial.C a * y)) = 0 := by
    rw [pull_value c site]
    change ev (f - MvPolynomial.C a * y) = 0
    rw [map_sub, map_mul, MvPolynomial.eval_C, show a = ev f / ev y from rfl,
      div_mul_cancel₀ _ good, sub_self]
  obtain ⟨D, hD⟩ := old_surj c e
  refine ⟨a, ⟨D, ?_, ?_⟩, ?_⟩
  · rw [← pull_value c site, hD, sel.1]
    exact one_ne_zero
  · apply old_zero c
    rw [map_mul, hD, sel.2.2, zero, map_zero, mul_zero]
  rintro b ⟨t, nt, ht⟩
  have kill := (boundary_here c site sel).2.2 _ ht
  rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C] at kill
  exact (eq_div_iff good).mpr (sub_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left nt)).symm

end
end RF.CyclicRootRoles.At22.FixChart
