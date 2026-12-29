module

public import Cyc22TwistedCyclo

public section

/- Rank/support only, not the radial derivative or a metric condition. -/
namespace Cyc22.LengthInterface.Boundary.Gate.Root

variable {z w : ℂ} {A V : Finset G}

private theorem exists_fault (q : ℂ) (A V : Finset G) :
    (∃ f, f ≠ 0 ∧ Fault q A V f) ↔ ¬ Clear q A V := by
  constructor
  · rintro ⟨f,hf,ht⟩ h
    exact hf (h f ht)
  intro h
  by_contra no
  apply h
  intro f ht
  by_contra hf
  exact no ⟨f,hf,ht⟩

theorem same_solid (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (ha : A.card = 11) (hv : V.card = 11) : Solid z A V ↔ Solid w A V := by
  unfold Solid
  rw [exists_fault z,exists_fault w,same_clear hz hw,same_whole hz hw ha hv]

theorem same_live (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (ha : A.card = 11) (hv : V.card = 11) : Live z A V ↔ Live w A V := by
  rw [live_solid z ha hv,live_solid w ha hv,same_solid hz hw ha hv,same_solid hz hw hv ha]

/-- At target root z, the untwisted row/column translations leave the
    product of the two multipliers in the exponent of the source root. -/
theorem twist (hz : IsPrimitiveRoot z 22) (a b : Step) :
    IsPrimitiveRoot (z ^ (a.1*b.1).val.val) 22 ∧
      Aligned (z ^ (a.1*b.1).val.val) z a b :=
  ⟨primitive_power hz _,RingEquiv.refl ℂ,rfl⟩

end Cyc22.LengthInterface.Boundary.Gate.Root
