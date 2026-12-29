module

public import Cyc22BandEight64FullSignedLongCover
public import Cyc22BandEight64FullSignedColumns
import Mathlib.Order.Fin.Basic

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- The address is joint: the row indices are not used independently
of the two ordered column layers. -/
@[expose] def address : Fin 67 → Fin 37 × Fin 462 :=
  ![(0,312),(1,339),(4,305),(10,87),(10,139),(10,290),(10,305),(10,374),
    (11,339),(12,339),(14,359),(16,339),(17,359),(18,339),(19,87),(19,139),
    (19,290),(19,305),(19,374),(20,339),(21,339),(22,312),(23,305),(25,87),
    (25,139),(25,290),(25,305),(25,374),(26,31),(26,32),(26,35),(26,54),
    (26,87),(26,109),(26,139),(26,179),(26,290),(26,305),(26,374),(27,339),
    (29,87),(29,139),(29,290),(29,305),(29,374),(31,20),(31,35),(31,45),
    (31,51),(31,54),(31,55),(31,299),(31,344),(31,361),(31,365),(34,20),
    (34,35),(34,40),(34,45),(34,51),(34,54),(34,55),(34,211),(34,299),
    (34,344),(34,361),(34,365)]

/-- Occurrence of the column and row indices in the full signed table. -/
abbrev Has (k : Fin 37) (r : Fin 462) : Prop := ∃ l, address l = (k,r)

/-- Row exponents selected by a full signed slot. -/
abbrev A (l : Fin 67) := rowExponents (address l).2
/-- Column exponents selected by a full signed slot. -/
abbrev B (l : Fin 67) := columns (address l).1

theorem address_injective : Function.Injective address := by
  let key : Fin 67 → ℕ := fun l => 462*(address l).1.val + (address l).2.val
  have h : StrictMono key := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    unfold key
    fin_cases i <;> decide
  intro i j he
  apply h.injective
  unfold key
  rw [he]

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
