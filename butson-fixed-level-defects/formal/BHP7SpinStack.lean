module

public import BHP7SignRows
public import BHC5RemainderStack
public import BHP7Attach

public section

/-! All four primitive evaluations, one vector on the original cells.
Only the coefficients are descended. The slot index is the degree of
the rational cyclotomic remainder, not a supplied list of embeddings. -/

noncomputable section
open Butson.SheetMeasure
namespace Butson.EightGap.Spin

/-- A physical cell and one degree in the eighth-root power basis. -/
abbrev Slot := Cell × Fin (Nat.totient 8)

variable {H : Seed} {z : ℂ}

/-- Rational coefficient expansion of each signed eigenvalue equation. -/
@[expose] def simultaneous (e : Labels H z) (b : Bool) : Matrix Slot Cell ℚ :=
  Matrix.of fun r q => (Cyclo.piece 8 (e.code r.1 q)).coeff r.2.val * weight ℚ b r.1 q

theorem stack_link (s : Core H) (hz : IsPrimitiveRoot z 8) (e : Labels H z)
    (b : Bool) (x : Cell → ℂ) :
    x ∈ mode (family H) (sign ℂ b) ↔
      ((simultaneous e b).map Cyclo.intoC).mulVec x = 0 := by
  let F := fun (p : Cell) (u : (ZMod 8)ˣ) =>
    ∑ q, Cyclo.conjugate z u ^ e.code p q * (weight ℂ b p q * x q)
  have each (u : (ZMod 8)ˣ) :
      (family H u).mulVec x = sign ℂ b • x ↔ ∀ p, F p u = 0 := by
    change (rectangle (Cyclo.twist H u)).mulVec x = _ ↔ _
    rw [sign_rows (s.powered u)]
    simp only [F, e.twist_code]
  have slice (p : Cell) :
      (∀ u, F p u = 0) ↔ ∀ n : Fin (Nat.totient 8),
        ((simultaneous e b).map Cyclo.intoC).mulVec x (p,n) = 0 := by
    unfold F
    rw [Cyclo.complex_slots hz (e.code p) (fun q => weight ℂ b p q * x q)]
    refine forall_congr' (fun n => ?_)
    change _ ↔ (∑ q, Cyclo.intoC
      ((Cyclo.piece 8 (e.code p q)).coeff n.val * weight ℚ b p q) * x q) = 0
    simp only [map_mul, cast_weight, mul_assoc]
  constructor
  · intro h
    funext r
    rcases r with ⟨p,n⟩
    exact (slice p).mp (fun u => (each u).mp (h u) p) n
  · intro h u
    exact (each u).mpr (fun p => (slice p).mpr (fun n => congrFun h (p,n)) u)

end Butson.EightGap.Spin
end
