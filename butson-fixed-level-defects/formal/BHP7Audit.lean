module

public import BHP7Frame
public import BHP7SpinSingle
public import BHP7SpinStack
public import BHP7Dyadic

public section

/-! The four inputs are arrays, not claimed nullities. Each check
takes its coefficient matrix from the same signed corner labels. -/

noncomputable section
open Butson.SheetMeasure
namespace Butson.EightGap.Spin

/-- Four proposed kernel descriptions for angular and radial equations over both fields. -/
structure Four (z : ℂ) where
  /-- Fifteen free coordinates for the single angular equation system. -/
  sp : Frame (Exact z) Cell Cell 15
  /-- Five free coordinates for the single radial equation system. -/
  sm : Frame (Exact z) Cell Cell 5
  /-- Twelve free coordinates for the stacked rational angular equations. -/
  jp : Frame ℚ Slot Cell 12
  /-- Two free coordinates for the stacked rational radial equations. -/
  jm : Frame ℚ Slot Cell 2

variable {H : Seed} {z : ℂ}

/-- All four kernel descriptions satisfy the matrix identities for the specified exponents. -/
@[expose] def Accept (e : Labels H z) (f : Four z) : Prop :=
  f.sp.Checks (ordinary e true) ∧ f.sm.Checks (ordinary e false) ∧
  f.jp.Checks (simultaneous e true) ∧ f.jm.Checks (simultaneous e false)

theorem sectors (s : Core H) (hz : IsPrimitiveRoot z 8) (e : Labels H z)
    (f : Four z) (h : Accept e f) : Sectors H := by
  rcases h with ⟨ap,am,cp,cm⟩
  constructor
  · simpa [sign] using!
      Frame.read ap (incl z) (mode (single H) (sign ℂ true)) (ordinary_link s e true)
  · simpa [sign] using!
      Frame.read am (incl z) (mode (single H) (sign ℂ false)) (ordinary_link s e false)
  · simpa [sign] using!
      Frame.read cp Cyclo.intoC (mode (family H) (sign ℂ true)) (stack_link s hz e true)
  · simpa [sign] using!
      Frame.read cm Cyclo.intoC (mode (family H) (sign ℂ false)) (stack_link s hz e false)

theorem transport (s : Core H) (hz : IsPrimitiveRoot z 8) (e : Labels H z)
    (f : Four z) (h : Accept e f) :
    (∀ {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
      (K : Matrix J J ℝ), RealHadamard K → Readout K H) ∧
    ∀ r : ℕ, RealHadamard (dyadic r) ∧ Readout (dyadic r) H := by
  have p := sectors s hz e f h
  constructor
  · intro J _ _ _ K k
    exact ordered_readout k (Fintype.card_fin 6) s p
  · exact dyadic_readout (Fintype.card_fin 6) s p

end Butson.EightGap.Spin
end
