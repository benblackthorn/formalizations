module

public import ConductorDescent.Statements.NineteenProfiles
import ConductorDescent.Support.Nineteen.ProfileIdentities
import ConductorDescent.Interval.NineteenSymmetry
import Mathlib.Tactic.FinCases

/-!
# Tripling reaches all eighteen nonidentity lags
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Interval.Nineteen

variable {w v : Word} {D : Profiles} {t : Time} {a : Digit}

private theorem four_count (U : Multiset Digit) (shape : Symmetric U ∨ Asymmetric U)
    (ha : a ≠ 0) : U = {a,a,a,2*a} ↔ U.count a = 3 := by
  rcases shape with ⟨b,c,hb,hc,rfl⟩ | ⟨b,hb,rfl⟩
  · revert a b c
    decide +kernel
  revert a b
  decide +kernel

private theorem Fits.biased_at (h : Fits w v D) (ht : t ≠ 1) (ha : a ≠ 0) :
    D t = {a,a,a,2*a} ↔ Bias (tally w v t) a := by
  have shape := (profile_shapes_at_nineteen.2 w v D h t ht).2.1
  rw [four_count _ shape ha]
  change _ ↔ a ≠ 0 ∧ N w v t a = 22
  rw [(h t ht).2.2.2 a ha, and_iff_right ha]
  omega

private theorem Fits.biased (h : Fits w v D) (ht : t ≠ 1) :
    Asymmetric (D t) ↔ Biased w v t := by
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,(h.biased_at ht ha).mp e⟩
  rintro ⟨a,ha⟩
  exact ⟨a,ha.1,(h.biased_at ht ha.1).mpr ha⟩

private theorem Fits.advance (h : Fits w v D) (ht : t ≠ 1) (ht' : Asymmetric (D t)) :
    Asymmetric (D (t^3)) ∧
      (Asymmetric (D (t^2)) → D (t^2) = (D t).map (fun d => 2*d)) := by
  obtain ⟨a,ha,e⟩ := ht'
  obtain ⟨s,c⟩ := h.bins.low_powers ht
  obtain ⟨cube,square⟩ := h.bins.propagate ht ((h.biased_at ht ha).mp e)
  refine ⟨(h.biased c).mpr cube, fun hs => ?_⟩
  have y := square ((h.biased s).mp hs)
  rw [(h.biased_at s y.1).mpr y,e]
  simp [mul_comm a 2]

private theorem transitive {u : Time} (ht : t ≠ 1) (hu : u ≠ 1) :
    ∃ i : Fin 18, t ^ (3 ^ i.val) = u := by
  have all : ∀ x y : ZMod 19, x ≠ 0 → y ≠ 0 → ∃ i : Fin 18, 3 ^ i.val * x = y := by
    decide +kernel
  obtain ⟨i,e⟩ := all t.toAdd u.toAdd ht hu
  refine ⟨i, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact e

private theorem Fits.everywhere (h : Fits w v D) (ht : t ≠ 1) (ht' : Asymmetric (D t)) :
    ∀ u, u ≠ 1 → Asymmetric (D u) := by
  have chain (j : ℕ) : t^(3^j) ≠ 1 ∧ Asymmetric (D (t^(3^j))) := by
    induction j with
    | zero => simpa using And.intro ht ht'
    | succ j ih =>
      rw [pow_succ,pow_mul]
      exact ⟨(h.bins.low_powers ih.1).2, (h.advance ih.1 ih.2).1⟩
  intro u hu
  obtain ⟨i,rfl⟩ := transitive ht hu
  exact (chain i.val).2

private theorem Fits.symmetric (h : Fits w v D) (ht : t ≠ 1) : Symmetric (D t) := by
  apply (profile_shapes_at_nineteen.2 w v D h t ht).2.1.resolve_right
  intro asym
  obtain ⟨a,ha,high⟩ := (h.biased ht).mp asym
  have even := h.bins.even ht
  unfold EvenBins Bins at even
  fin_cases a <;> norm_num at ha <;> norm_num at high <;> omega

end Order19

/-- Tripling propagates asymmetry. Doubling an asymmetric profile whose double
is asymmetric doubles the exponents. The ninth doubling contradicts reversal. -/
theorem tripling_at_nineteen :
  (∀ x : ZMod 19, x ≠ 0 → ∃ i : Fin 18, x = 3 ^ i.val) ∧
  (2 : ZMod 19) ^ 9 = -1 ∧ (2 : Digit) ^ 9 = 2 ∧
  ∀ w v D, Fits w v D →
    (∀ t, t ≠ 1 → Asymmetric (D t) →
      Asymmetric (D (t ^ 3)) ∧
      (Asymmetric (D (t ^ 2)) → D (t ^ 2) = (D t).map (fun d => 2 * d)) ∧
      ∀ u, u ≠ 1 → Asymmetric (D u) ∧ D (u ^ 2) = (D u).map (fun d => 2 * d)) ∧
    ∀ t, t ≠ 1 → Symmetric (D t) := by
  refine ⟨by decide +kernel,by decide,by decide,fun w v D h => ⟨?_,fun _ ht => h.symmetric ht⟩⟩
  intro t ht ha
  obtain ⟨cube,square⟩ := h.advance ht ha
  refine ⟨cube,square,fun u hu => ?_⟩
  have all := h.everywhere ht ha
  exact ⟨all u hu,(h.advance hu (all u hu)).2 (all _ (h.bins.low_powers hu).1)⟩

theorem tripling_at_nineteen_statement : TriplingAtNineteen :=
  tripling_at_nineteen

end ConductorDescent.Statements
