module

public import Cyc22L198LastTorsion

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

/- Projection to the original special chart, before the extra
   contraction; not asserted to factor on its whole target. -/
/-- Evaluation in the special patch after undoing the coordinate rescaling. -/
abbrev oldImage : Ambient →ₐ[ℂ] Old c :=
  (residue c).comp ((intoAfter c).comp (shrink c))

/-- Special graph ideal in the chosen position and reciprocal chart. -/
abbrev specialIdeal := special (speed c) c.L (.inl c.I)

theorem old_surj (e : Old c) : ∃ u, oldImage c u = e := by
  obtain ⟨E, he⟩ := residue_preimage c e
  obtain ⟨v, hv⟩ := raw_preimage c E
  refine ⟨stretch c v, ?_⟩
  change residue c (intoAfter c (shrink c (stretch c v))) = e
  rw [left, hv, he]

theorem pull_eps : shrink c epsVar = varAt .base := by
  rw [← map_base c, left]

theorem old_zero (u : Ambient) (hu : oldImage c u = 0) :
    u ∈ specialIdeal c := by
  obtain ⟨b, hb⟩ := (residue_zero c (intoAfter c (shrink c u))).mp hu
  obtain ⟨v, hv⟩ := raw_preimage c b
  have kernel : u - epsVar * stretch c v ∈ J c := by
    apply (exact_kernel c _).mpr
    rw [map_sub, map_mul, pull_eps, left, map_sub, map_mul, hv]
    change toClosure (base c) (intoAfter c (shrink c u) - base c * b) = 0
    rw [hb, sub_self, map_zero]
  have leftIn : J c ≤ specialIdeal c := le_sup_left
  have rightIn : Ideal.span ({epsVar} : Set Ambient) ≤ specialIdeal c := le_sup_right
  have eps : epsVar ∈ specialIdeal c :=
    rightIn (Ideal.subset_span (show epsVar ∈ ({epsVar} : Set Ambient) from rfl))
  have prod := (specialIdeal c).mul_mem_left (stretch c v) eps
  rw [mul_comm] at prod
  have both := (specialIdeal c).add_mem (leftIn kernel) prod
  rwa [sub_add_cancel] at both

variable {p : Old c →ₐ[ℂ] ℂ} {e : Old c}

theorem kill_special (site : Site c p) (sel : Selects (c := c) p e)
    (u : Ambient) (hu : u ∈ specialIdeal c) : p (oldImage c u) = 0 := by
  let K := RingHom.ker (p.comp (oldImage c)).toRingHom
  have inc : specialIdeal c ≤ K := by
    apply sup_le
    · intro v hv
      change p (residue c (intoAfter c (shrink c v))) = 0
      obtain ⟨f, act, _⟩ := descended c site sel
      rw [← act, (exact_kernel c v).mp hv, map_zero]
    apply Ideal.span_le.mpr
    intro v hv
    have t : v = epsVar := hv
    subst v
    change p (residue c (intoAfter c (shrink c epsVar))) = 0
    rw [pull_eps]
    change p (specialize (base c) (base c)) = 0
    rw [parameter_zero, map_zero]
  exact inc hu

end
end RF.CyclicRootRoles.At22.FixChart
