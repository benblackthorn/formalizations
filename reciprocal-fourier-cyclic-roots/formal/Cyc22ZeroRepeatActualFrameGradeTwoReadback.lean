module

public import Cyc22BandEightOneRepeatPhysicalGrades11And12
public import Cyc22ZeroRepeatActualFrameGradeTwo
import Cyc22ZeroRepeatActualCenteredLongFourth
public import Cyc22ZeroRepeatCenteredLeadingWeightReadback

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Polynomial Matrix
open scoped BigOperators Classical
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight (leading_read)

theorem centered_e2_read {S : Finset K} (u : OmittedFive S) :
    centeredE2 u.t = u.e2 := by
  unfold centeredE2 OmittedFive.e2
  ring

/-- All three actual leading weights, in pair order (xy,xz,yz), have one
nonzero factor. The field-root derivative denominators are unchanged. -/
theorem ordered_frame_leading_readback {V : Shore} (w : OppositeFrame V)
    (sep : Disjoint (keys V w.beta) (keys V (opp w.beta)))
    (h : Fin 3 ≃ ↥((keys V w.beta ∪ keys V (opp w.beta))ᶜ))
    (z : Fin 5 → K) (hz : Function.Injective z) (o y : K) (hy : y ≠ 0)
    (R : OrderedThreeFrame z (fun t => (h t).val) (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps) :
    ∃ scale : K, scale ≠ 0 ∧
      R.w y = ![scale*w.keyWeight w.z,scale*w.keyWeight w.y,scale*w.keyWeight w.x] := by
  let C := keys V w.beta
  let N := keys V (opp w.beta)
  let H := (C∪N)ᶜ
  let dh := (Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det
  let fac := -8*y*(Matrix.vandermonde z).det*dh*(288 : K)⁻¹
  let scale := fac*commonKeyWeight H w.x w.y w.z
  have pair (i j l m : K) (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hn : N = {i,j,l}) :
      fac*commonKeyWeight H i j l ≠ 0 ∧
      4*centeredLeading (centeredKeys z o)
        (centeredKeys (pairedLongLabels (fun t => (h t).val) i j) m)*(-2*(y*(i-j))) =
      (fac*commonKeyWeight H i j l)*w.keyWeight l :=
    centered_physical_main_leading_weight C N sep h z hz i j l y o m hi hil hjl hn hy
      rfl rfl leading_read
  have h0 := pair w.x w.y w.z (R.means 0) w.xy w.xz w.yz w.minor
  have h1 := pair w.x w.z w.y (R.means 1) w.xz w.xy w.yz.symm
    (by
      unfold N
      rw [w.minor]
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr Iff.rfl or_comm)
  have h2 := pair w.y w.z w.x (R.means 2) w.yz w.xy.symm w.xz.symm
    (by
      unfold N
      rw [w.minor]
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_comm.trans or_assoc)
  rw [commonKeyWeight_swap_last] at h1
  rw [commonKeyWeight_cycle] at h2
  refine ⟨scale,h0.1,?_⟩
  funext i
  fin_cases i
  · exact h0.2
  · exact h1.2
  · exact h2.2

/-- Exact normalized grade-two readback of the archived centered row/column
node records, on each actual omitted x,y,z key. -/
theorem ordered_frame_qtwo_readback {V : Shore} (w : OppositeFrame V)
    (z : Fin 5 → K) (H : Fin 3 → K) (o δ y : K)
    (R : OrderedThreeFrame z H (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps) :
    R.q₂ δ y =
      ![reducedLongShortTwo R.r.e2 y (w.z-w.o) w.x w.y+(δ*(w.z-w.o))^2/2,
        reducedLongShortTwo R.r.e2 y (w.y-w.o) w.x w.z+(δ*(w.y-w.o))^2/2,
        reducedLongShortTwo R.r.e2 y (w.x-w.o) w.y w.z+(δ*(w.x-w.o))^2/2] := by
  let N : Fin 3 → K := ![w.x,w.y,w.z]
  have root (p : Fin 3) :
      R.b₂ p = R.r.e2*(-(pairOmit N p-w.o)^2/2) := by
    change centeredE2 (centeredKeys z o) *
      centeredE2 (centeredKeys (pairedLongLabels H (pairLeft N p) (pairRight N p)) (R.means p)) = _
    rw [← R.row_read,← R.col_read p,centered_e2_read,centered_e2_read,
      actual_omitted_e2 _ _ _ R.epsSign (R.omittedOutside p) (R.c p)]
  funext p
  rw [OrderedThreeFrame.q₂,root p]
  fin_cases p <;>
    simp [OrderedThreeFrame.a,OrderedThreeFrame.h,pairOmit,pairLeft,pairRight,N,
      reducedLongShortTwo] <;> ring

/-- Same-angle physical grades 11–13 force the literal row e2, with both
leading/centered readbacks now proved. The remaining input R specifies the
actual ordered frame, not a coefficient or moment hypothesis. -/
theorem actual_ordered_frame_grade_two_bound
    {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (z : Fin 5 → K) (hz : Function.Injective z) (o δ y : K) (hy : y ≠ 0)
    (h : let w := originalOppositeFrame hV; Fin 3 ≃ ↥((keys V w.beta ∪ keys V (opp w.beta))ᶜ))
    (R : let w := originalOppositeFrame hV
      OrderedThreeFrame z (fun t => (h t).val) (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps)
    (zero :
      let w := originalOppositeFrame hV
      ∀ d < 16, (expPairedMainAfter z (fun t => (h t).val) (![w.x,w.y,w.z] : Fin 3 → K)
        (o+δ+y) (o+δ-y)).coeff d = 0) :
    R.r.e2 = δ^2-y^2 := by
  let w := originalOppositeFrame hV
  have same := (frame_matches_positive_columns hV beta hb).1
  have s : Disjoint (keys V w.beta) (keys V (opp w.beta)) := by simpa only [same] using sep
  obtain ⟨scale,nz,read⟩ := ordered_frame_leading_readback w s h z hz o y hy R
  exact actual_ordered_frame_grade_two hV beta hb sep z (fun t => (h t).val)
    o δ y scale nz R read (ordered_frame_qtwo_readback w z _ o δ y R) zero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
