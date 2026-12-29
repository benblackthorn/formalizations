module

public import BHT1CurveReadback
public import BHT1TensorIndex

public section

/- The type comparison uses Conclusions from BHT1TensorIndex.
   This module includes proofs. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure.Physical (Balanced)

/-- Tensor index law with dimensions measured by velocities of curves in the two matrix images. -/
@[expose] def VelocityIndexLaw : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) (H : Matrix J J ℂ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card J)
    (ht : ∀ i j, H i j ^ k = 1)
    (gram : H * H.conjTranspose = (Fintype.card J : ℂ) • (1 : Matrix J J ℂ)),
    letI : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
    letI : NeZero k := ⟨hk.ne'⟩
    let hz := Complex.isPrimitiveRoot_exp k hk.ne'
    let h := balance_of_bh H hk hn ht gram
    let A := action H hz ht h
    let C := cyclic H hz ht h
    let c := Curve.dimension (Set.range (A.comp C.subtype))
    let g := Curve.dimension (Set.range A)
    Conclusions C (pair H) c g ∧
      ((Set.range fun x => (A x).det).Finite → Conclusions C H c g)

end Butson.TensorScale.Literal
