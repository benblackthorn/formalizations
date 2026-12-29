module

public import BHP9ClockPhysical

import BHP9ClockSites
import BHP9ClockSplit

public section

/- The ordered repeated Fourier clock contributes one synchronized
   dot-product label. Scalar descent remains over two actual fields. -/
noncomputable section
namespace BHP9.Clock
open Butson.SheetMeasure (rectangle)
open Butson.SheetMeasure.Partial (raw)
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal.Bridge (letters)
open Grid (sites labels square forward backward gain basis cells eigen reciprocal)
open ProductFrame (split_rank)

variable {I : Type} [Fintype I] [DecidableEq I]
  {q : ℕ} [NeZero q] {η : ℂ}

private theorem family (H : Matrix I I ℂ) (hz : IsPrimitiveRoot η q)
    {U : Type} (pick : U → (ZMod q)ˣ) (r : ℕ) :
    mult (fun u => letters q (inflate q H η) (pick u)) 1 r =
      repeated (fun u => letters q H (pick u))
        (fun t : ZMod q => fun u => cancel η t (pick u)) r := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q : q ≠ 0)
  have inv := basis hz hq
  refine (split_rank r (sites I q)
    (fun u => letters q (inflate q H η) (pick u)) (fun u => letters q H (pick u))
    (fun u => rectangle (raw η (pick u))) (square (forward q η)) (square (backward q η))
    (fun u => gain η (pick u)) (fun z u => cancel η (tag (labels q r z)) (pick u))
    inv.1 inv.2 (fun u => cells H η (pick u)) (fun u => eigen hz hq (pick u))
    (fun z u => reciprocal hz z (pick u))).trans ?_
  exact Equiv.sum_comp (labels q r)
    (fun p => mult (fun u => letters q H (pick u)) (fun u => cancel η (tag p) (pick u)) r)

theorem aggregate (H : Matrix I I ℂ) (hz : IsPrimitiveRoot η q) :
    Aggregate q H η :=
  ⟨fun r => family H hz (fun _ : Unit => 1) r, fun r => family H hz id r⟩

variable [Nonempty I]

theorem transfer {H : Matrix I I ℂ} (six : Fintype.card I = 6)
    (hb : Balanced H) (roots : ∀ i j, H i j ^ 12 = 1)
    (divides : 12 ∣ q) (hz : IsPrimitiveRoot η q)
    (lo : Lower (realDim H)) (hi : Upper (jointDim H))
    (a : ∀ r, Fin r → I) (b : ∀ r, Fin r → I × ZMod q) :
    (∀ r : ℕ, Fintype.card (Fin r → I × ZMod q) = (6*q)^r) ∧
      Bound H a ∧ Bound (inflate q H η) b :=
  fixed six hb roots divides hz (aggregate H hz) lo hi a b

end BHP9.Clock
end
