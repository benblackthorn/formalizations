module

public import RFT31IncidenceClasses
public import RFT31IncidenceLags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

variable {K : Subfield ℂ}

omit [NeZero n] in
theorem pooled_mem (K : Subfield ℂ) (k : ZMod n) : pooled k ∈ K := by
  have ht : (2 : ℂ) ∈ K := by simp
  unfold pooled
  split
  · exact ht
  · exact K.mul_mem ht (K.add_mem (natCast_mem K n) K.one_mem)

theorem opposite_mem (hw : ∀ k, profile ω v k ∈ K) (k : ZMod n) :
    opposite ω v k ∈ K :=
  K.sub_mem (pooled_mem K k) (hw k)

/-- The original nonzero lags, retaining the fixed term as a labelled occurrence. -/
theorem constraints_rigid (hx : torsion x) (hv : torsion v) (hr : relation x v d)
    (hs : noSlopes x) (b : ZMod n → ℤ) (h0 : b 0 = 0)
    (hb : ∀ r : Constraint x v d, jump b r.h d r.i = jump b r.h d r.j) :
    ∀ j, b j = 0 :=
  hs b h0 (constraints_vanish hx hv hr hb)

theorem fixed_binding (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hw : ∀ k, profile ω v k ∈ K)
    (hc : connected K (profile ω v)) (hx : torsion x) (he : profile ω x = profile ω v) :
    relation x v 0 ∧ noSlopes x :=
  ⟨same_relation hω he, fixed_no_slopes hω hk hw hc hx he⟩

/-- Crucially, connectedness is tested on pooled minus the fixed profile. -/
theorem mate_binding (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hv : fixedOrder v C) (hw : ∀ k, profile ω v k ∈ K)
    (hc : connected K (opposite ω v)) (hx : torsion x) (hm : mating v x) :
    relation x v 1 ∧ noSlopes x :=
  ⟨mate_relation hm, fixed_no_slopes hω hk (opposite_mem hw) hc hx
    (opposite_profile hω hx (fixed_torsion hv) hm)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
