module

public import Cyc22L198NearbyRows
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Cyc22L198LocalNakayama
import Mathlib.Data.Fintype.Option
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Polynomial.Basic

public section

namespace RF.CyclicRootRoles.At22.Nearby
open MvPolynomial
noncomputable section

/-- Cancellation of the actual graph parameter survives any localization
    of its ambient polynomial ring, in particular at the marked point. -/
theorem localized_parameter_cancel {h : Weight} {i : G} {m : Mark}
    {S : Type*} [CommRing S] [Algebra Ambient S]
    (M : Submonoid Ambient) [IsLocalization M S] (x : S)
    (hit : algebraMap Ambient S epsVar * x ∈
      (graphClosure h i m).map (algebraMap Ambient S)) :
    x ∈ (graphClosure h i m).map (algebraMap Ambient S) := by
  let a := algebraMap Ambient S
  let I := graphClosure h i m
  change a epsVar * x ∈ I.map a at hit
  obtain ⟨⟨u, d⟩, hd⟩ := IsLocalization.surj M x
  have eq_d : x * a d.val = a u := hd
  have pre : a (epsVar*u) ∈ I.map a := by
    rw [map_mul, ← eq_d, ← mul_assoc]
    exact (I.map a).mul_mem_right _ hit
  obtain ⟨c, hc, test⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (epsVar*u)).mp pre
  have pass : epsVar*(c*u) ∈ I := by
    rw [← mul_assoc, mul_comm epsVar c, mul_assoc]
    exact test
  have out : a u ∈ I.map a :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I u).mpr
      ⟨c, hc, parameter_cancel pass⟩
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S d)).mp
  change a d.val * x ∈ I.map a
  rw [mul_comm, eq_d]
  exact out

/-- In the ambient local ring, the chosen square rows generate the
    actual saturated ideal. This is stronger than a square subsystem:
    all original equations hold on its nearby zero set. -/
theorem chart_local_generation {h : Weight} {i : G} {m : Mark} {z : Pair}
    (point : atBoundary h i m z) (one : localUnitLength h i m z)
    {S : Type*} [CommRing S] [Algebra Ambient S]
    [(RingHom.ker (eval (evaluateAt z))).IsPrime]
    [IsLocalization.AtPrime S (RingHom.ker (eval (evaluateAt z)))] :
    ∃ s b : Option Slot → Ambient,
      let F : Option Slot → Ambient := fun j =>
        s j * (X (.some j) - C (evaluateAt z (.some j))) - epsVar * b j
      (∀ j, eval (evaluateAt z) (s j) ≠ 0) ∧
      (∀ j, F j ∈ graphClosure h i m) ∧
      (graphClosure h i m).map (algebraMap Ambient S) =
        (Ideal.span (Set.range F)).map (algebraMap Ambient S) := by
  classical
  let e := eval (evaluateAt z)
  let p := RingHom.ker e
  let a := algebraMap Ambient S
  let : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p
  let select (j : Option Slot) := cleared_coordinate point one (.some j)
  let s (j : Option Slot) := Classical.choose (select j)
  let b (j : Option Slot) := Classical.choose (Classical.choose_spec (select j))
  let F (j : Option Slot) :=
    s j * (X (.some j) - C (evaluateAt z (.some j))) - epsVar * b j
  have chosen (j : Option Slot) : e (s j) ≠ 0 ∧ F j ∈ graphClosure h i m :=
    Classical.choose_spec (Classical.choose_spec (select j))
  refine ⟨s, b, fun j => (chosen j).1, fun j => (chosen j).2, ?_⟩
  let I := (graphClosure h i m).map a
  let J := (Ideal.span (Set.range F)).map a
  let Q := J ⊔ Ideal.span ({a epsVar} : Set S)
  change I = J
  have sub : J ≤ I :=
    Ideal.map_mono (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (chosen j).2))
  have var_eps : a epsVar ∈ Q := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have var_diff (j : MovingSlot) : a (X j - C (evaluateAt z j)) ∈ Q := by
    cases j with
    | none =>
      change a (epsVar - C 0) ∈ Q
      simpa only [map_zero, sub_zero] using var_eps
    | some j =>
      have fj : a (F j) ∈ Q :=
        Ideal.mem_sup_left (Ideal.mem_map_of_mem a (Ideal.subset_span ⟨j, rfl⟩))
      have ej : a (epsVar*b j) ∈ Q := by
        rw [map_mul]
        exact Q.mul_mem_right _ var_eps
      have both := Q.add_mem fj ej
      dsimp only [F] at both
      rw [← map_add, sub_add_cancel, map_mul] at both
      have allowed : (s j : Ambient) ∈ p.primeCompl := (chosen j).1
      have unit : IsUnit (a (s j)) := IsLocalization.map_units S (⟨s j, allowed⟩ : p.primeCompl)
      exact (Ideal.unit_mul_mem_iff_mem Q unit).mp both
  let q := Ideal.Quotient.mk Q
  have same : q.comp a = (q.comp a).comp (C.comp e) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, e, eval_C]
    intro j
    have test := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr (var_diff j)
    simpa only [RingHom.comp_apply, e, eval_X, map_sub, sub_eq_zero] using test
  have reduction : I ≤ Q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have zero : e f = 0 := point.2.2 f (Ideal.mem_sup_left hf)
    have eq := DFunLike.congr_fun same f
    change q (a f) = q (a (C (e f))) at eq
    rw [zero, map_zero, map_zero, map_zero] at eq
    exact (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mp eq
  have t0 : epsVar ∈ p := by
    change eval (evaluateAt z) epsVar = 0
    rw [epsVar, eval_X]; rfl
  have tmax : a epsVar ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S p epsVar).mpr t0
  have fin : (graphClosure h i m).FG := IsNoetherian.noetherian _
  exact LocalAlgebra.eq_of_regular_parameter (fin.map a) tmax sub reduction
    (localized_parameter_cancel (h := h) (i := i) (m := m) (S := S) p.primeCompl)

end
end RF.CyclicRootRoles.At22.Nearby
