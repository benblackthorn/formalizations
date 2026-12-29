module

public import Cyc22SquareTideKeyList

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Use t^i before row r, then multiply t^(i−r) by vane M t. -/
@[expose] def probeAt (r : ℕ) (M : Finset Key) (i : ℕ) (t : Key) : Key :=
  if i<r then t^i else vane M t * t^(i-r)

/-- Evaluate the s test rows at the ordered keys of N. -/
@[expose] def probe (r s : ℕ) (M N : Finset Key) : Matrix (Fin s) (Fin s) Key :=
  Matrix.of fun i j => probeAt r M i.val (keyAt N j)

theorem probe_null {r s : ℕ} {M N : Finset Key}
    (n : N.card=s) (v : Key → Key) (i : Fin s) :
    (probe r s M N).mulVec (fun j => v (keyAt N j)) i =
      if i.val<r then moments N v i.val else moments N (damp M v) (i.val-r) := by
  change (∑ j : Fin s,probeAt r M i.val (keyAt N j) * v (keyAt N j))=_
  rw [keyAt_sum n (fun t => probeAt r M i.val t * v t)]
  by_cases k : i.val<r <;>
    simp [probeAt,k,moments,Cyc22.Shared93.Dual.moment,damp,mul_comm,mul_left_comm]

/-- The reduced test is an exclusion only. No reduction of a complex
kernel coefficient occurs: the failure of permits is the input. -/
theorem probe_required {r s : ℕ} {M N : Finset Key}
    (m : M.card+s=10) (n : N.card=s) (o : r<s)
    (k : ¬permits M N (10-r) r) : blank s (probe r s M N)=true := by
  by_contra e
  apply k
  intro v a b t c
  by_contra z
  apply e
  apply (blank_dead s _).mpr
  refine ⟨fun j => v (keyAt N j),?_,?_⟩
  · intro w
    obtain ⟨j,u⟩ := keyAt_surj n c
    have f : v (keyAt N j)=0 := congrFun w j
    exact z (u ▸ f)
  · funext i
    rw [probe_null n]
    have hi := i.isLt
    split
    · exact a _ (by omega)
    · exact b _ (by omega)

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
