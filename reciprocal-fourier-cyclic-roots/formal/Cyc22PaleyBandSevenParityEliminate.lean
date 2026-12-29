module

public import Cyc22PaleyBandSevenParityRecurrence
public import Cyc22PaleyBandSevenParityFrames

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]
variable {m : ℕ → K} {a b c d : K}

omit [CharP K 2] in
theorem Stair.four (s : Stair K m a b c d) (u : m 2 = 0) :
    m 4 = a*m 3 := by
  have e : m 4 = a*m 3 - b*m 2 + c*m 1 - d*m 0 := s.recStep 0
  simpa only [u,s.atZero,s.atOne,mul_zero,sub_zero,add_zero] using e

omit [CharP K 2] in
theorem Stair.five (s : Stair K m a b c d) (u : m 2 = 0) :
    m 5 = (a^2-b)*m 3 := by
  have e : m 5 = a*m 4 - b*m 3 + c*m 2 - d*m 1 := s.recStep 1
  rw [e,s.four u,u,s.atOne]
  ring

theorem Stair.six (s : Stair K m a b c d) (u : m 2 = 0) :
    m 6 = (a^3+c)*m 3 := by
  have e : m 6 = a*m 5 - b*m 4 + c*m 3 - d*m 2 := s.recStep 2
  rw [e,s.five u,s.four u,u]
  calc
    _ = (a^3+c)*m 3 - (2 : K)*a*b*m 3 := by ring
    _ = _ := by rw [binary_two,zero_mul,zero_mul,zero_mul,sub_zero]

omit [CharP K 2] in
theorem Stair.fifth (s : Stair K m a b c d) (u : m 2 = 0) (v : m 5 = 0) :
    a^2 = b := by
  rw [s.five u] at v
  exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (s.free u))

theorem Stair.sixth (s : Stair K m a b c d) (u : m 2 = 0) (v : m 6 = 0) :
    a^3 = c := by
  rw [s.six u] at v
  have h := (mul_eq_zero.mp v).resolve_right (s.free u)
  exact add_right_cancel (h.trans (twice_zero c).symm)

/-- Witness for the four prescribed exponents on these same nodes. -/
abbrev Dead (w : Wave K) (k : F) (p : Panel) (t : Kind) : Prop :=
  ∃ f : F → K, (∃ x ∈ p.points, f x ≠ 0) ∧
    traceAt p.points (tone w k) f 0 = 0 ∧ traceAt p.points (tone w k) f 1 = 0 ∧
    traceAt p.points (tone w k) f t.u = 0 ∧ traceAt p.points (tone w k) f t.v = 0

theorem eliminate (w : Wave K) {k : F} (hk : k ≠ 0)
    (p : Panel) (h : p.total = 0) (t : Kind) (he : Dead w k p t) :
    match t with
    | .straight => False
    | .gap => second (tone w k) p = 0
    | .fifth => first (tone w k) p ^ 2 = second (tone w k) p
    | .sixth => first (tone w k) p ^ 3 = first (tone w (-k)) p := by
  obtain ⟨f,hl,h₀,h₁,hu,hv⟩ := he
  have s : Stair K (traceAt p.points (tone w k) f)
      (first (tone w k) p) (second (tone w k) p)
      (first (tone w (-k)) p) (fourth (tone w k) p) :=
    ⟨next_at p h w k f,h₀,h₁,cubic_free p (tone_inj w hk) hl h₀ h₁⟩
  cases t
  · exact s.free hu hv
  · exact s.gap hu hv
  · exact s.fifth hu hv
  · exact s.sixth hu hv

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
