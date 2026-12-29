module

public import Cyc22SquareParadeSum

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

theorem stay_row {U V : Shore} {q : ℂ} {y : Site}
    (w : Site → ℂ) (i : ↥U) (j : ↥V) (ne : i.val≠y) :
    (rowPlan U y w * block q (U.erase y) V) i j=addr q i.val j.val := by
  let k : ↥(U.erase y) := ⟨i.val,Finset.mem_erase.mpr ⟨ne,i.property⟩⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [rowPlan,Matrix.of_apply,ite_eq_right ne,
      ite_eq_left (show i.val=k.val from rfl),one_mul]; rfl
  · intro m _ h
    have miss : i.val≠m.val := fun e => h (Subtype.ext e.symm)
    rw [rowPlan,Matrix.of_apply,ite_eq_right ne,ite_eq_right miss,zero_mul]
  · exact fun bad => (bad (Finset.mem_univ _)).elim

theorem restore_row {U V : Shore} {q : ℂ} {y : Site}
    (w : Site → ℂ) (i : ↥U) (j : ↥V) (same : i.val=y) :
    (rowPlan U y w * block q (U.erase y) V) i j=
    ∑ k∈U.erase y,((-1/w y)*w k)*addr q k j.val := by
  rw [Matrix.mul_apply]
  simp only [rowPlan,Matrix.of_apply,ite_eq_left same]
  exact site_sum (U.erase y) (fun k => ((-1/w y)*w k)*addr q k j.val)

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
