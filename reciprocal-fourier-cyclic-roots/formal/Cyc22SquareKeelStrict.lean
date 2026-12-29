module

public import Cyc22SquareKeelFit

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- On every physically positive first-eight profile the weak capacity
inequality improves to zero shared column keys. This is a necessity
argument on the actual masks; profile_counts alone cannot supply it. -/
theorem strict_keys {q : ℂ} (hq : IsPrimitiveRoot q 22) {p : Cell}
    (h : p ∈ Cover.directed high (losses q 9)) :
    high p.2=5 ∧ shared p.2=0 ∧ shared p.1=1 := by
  obtain ⟨raw,front⟩ := Finset.mem_filter.mp h
  obtain ⟨base,fit,loss⟩ := ((receiver q).member p).mp raw
  have l : Cover.physical q p < 9 := by
    have hw := ((receiver q).shape p).mp base
    rw [hw.1] at loss
    exact loss
  have nec := Cover.Moment.necessity hq statistics (receiver q).shape
  rcases nec p base fit front l with a|b|c
  · obtain ⟨_,m,d⟩ := Cover.Origin.read Cover.colA statistics a.2
    exact ⟨m,d,(Cover.Origin.read Cover.rowA statistics a.1).2.2⟩
  · obtain ⟨_,m,d⟩ := Cover.Origin.read Cover.colB statistics b.2
    exact ⟨m,d,(Cover.Origin.read Cover.rowB statistics b.1).2.2⟩
  · obtain ⟨_,m,d⟩ := Cover.Origin.read Cover.colC statistics c.2
    exact ⟨m,d,(Cover.Origin.read Cover.rowC statistics c.1).2.2⟩

end Keel

end Regular

end Grading

end Cyc22.Rect
