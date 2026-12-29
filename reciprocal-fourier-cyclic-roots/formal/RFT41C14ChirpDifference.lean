module

public import RFT41RootSlotIdeal

public section

/- Exact differences, not an expansion modulo the square of an ideal.
   Keep x₀−1, both full inverse families and only Eᵢ for i ≠ 0. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate
open RF.T41.RootSlots
open scoped BigOperators

/-- Set of positions carrying tangent equations. -/
@[expose] def keep : Set Key := {i | i ≠ 0}

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Normalized solution of the inverse and off-origin tangent equations. -/
structure Solution (q : ℂ) (X Y T : Key → R) : Prop where
  anchor : X 0 = 1
  time : ∀ i, X i * Y i = 1
  freq : ∀ j, frequency q X j * T j = 1
  deriv : ∀ i : Key, i ≠ 0 → tangent q Y T i = 0

variable {q : ℂ} {x y t : Key → ℂ} {X Y T : Key → R}

theorem equations :
    Solution q X Y T ↔ ∀ r : Row keep, equation keep q X Y T r = 0 := by
  constructor
  · intro s r
    cases r with
    | anchor => exact sub_eq_zero.mpr s.anchor
    | time i => exact sub_eq_zero.mpr (s.time i)
    | freq j => exact sub_eq_zero.mpr (s.freq j)
    | deriv i => exact s.deriv i.val i.property
  · intro e
    exact ⟨sub_eq_zero.mp (e .anchor),fun i => sub_eq_zero.mp (e (.time i)),
      fun j => sub_eq_zero.mp (e (.freq j)), fun i h => e (.deriv ⟨i,h⟩)⟩

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate
