module

public import Cyc22ActualPureFourierRelationAntipodalSupport
public import RFProtected_Legendre_Kary_Signed_PrimeFourierSupportBound
public import Mathlib.Data.ZMod.Basic

public section

/-! Pure Fourier parity on the original C22 forms, with prime support bound. For frequency j =
2r+s, the same positive root gives q^(ja) = q^(sa) (q²)^(ar). The coordinate support is counted
once per antipodal pair using its original low label. No flat expansion or mixed-cap theorem. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Embedding of the eleven ordered frequencies of a specified parity. -/
@[expose] def c22FourierParityEmbedding (s : Fin 2) : ZMod 11 ↪ Fin 22 where
  toFun r := ⟨2 * r.val + s.val, by
    have hr := ZMod.val_lt r
    have hs := s.isLt
    omega⟩
  inj' := by
    intro r t h
    apply ZMod.val_injective 11
    have he : 2 * r.val + s.val = 2 * t.val + s.val := congrArg Fin.val h
    omega

private theorem c22FourierParityEmbedding_hits (s : Fin 2) (j : Fin 22)
    (hj : j.val % 2 = s.val) : ∃ r : ZMod 11, c22FourierParityEmbedding s r = j := by
  have hjDiv : j.val / 2 < 11 := by
    have h := j.isLt
    omega
  let r : ZMod 11 := ((j.val / 2 : ℕ) : ZMod 11)
  refine ⟨r, Fin.ext ?_⟩
  change 2 * r.val + s.val = j.val
  have hr : r.val = j.val / 2 := ZMod.val_natCast_of_lt hjDiv
  have h := Nat.mod_add_div j.val 2
  omega

open Classical in
/-- Fourier labels with nonzero coefficients in a tagged relation. -/
@[expose] noncomputable def c22ActualFourierCoeffSupport (c : FourierTag22 → ℂ) : Finset (Fin 22) :=
  Finset.univ.filter fun j => c (Sum.inr j) ≠ 0

/-- Prime-length sequence of Fourier coefficients on the chosen parity. -/
def c22PureFourierPrimeWord (c : FourierTag22 → ℂ) (s : Fin 2) (r : ZMod 11) : ℂ :=
  c (Sum.inr (c22FourierParityEmbedding s r))

/-- Coordinate coefficients at the lower representatives of antipodal pairs. -/
@[expose] def c22AntipodalCoordinateProfile (c : FourierTag22 → ℂ) (a : ZMod 11) : ℂ :=
  c (Sum.inl (c22AntipodalLowSite ⟨a.val, ZMod.val_lt a⟩))

private theorem c22PureFourierSupport_map (c : FourierTag22 → ℂ) (s : Fin 2)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) :
    (supportSites (c22PureFourierPrimeWord c s)).map (c22FourierParityEmbedding s) =
      c22ActualFourierCoeffSupport c := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  · intro hj
    have hn : c (Sum.inr j) ≠ 0 := by
      simpa only [c22ActualFourierCoeffSupport, Finset.mem_filter,
          Finset.mem_univ, true_and] using hj
    obtain ⟨r, hr⟩ := c22FourierParityEmbedding_hits s j (hParity j hn)
    refine Finset.mem_map.mpr ⟨r, ?_, hr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [c22PureFourierPrimeWord, hr] using hn

private theorem c22_coordCoeff_eq_neg_positiveFourier_sum (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (a : Fin 22) :
    c (Sum.inl a) = -(∑ j : Fin 22, c (Sum.inr j) * q.val ^ (j.val * a.val)) := by
  let D := c22PhysicalProjectiveDecone q
  have hAt : (∑ i : FourierTag22, c i * D.coefficient i a) = 0 := by
    simpa only [ProjectiveDeconeData.coefficient, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.zero_apply] using
      congrArg (fun f : C22ProjectiveForm => f (coordinateVector a)) hRel
  have hCoord : (∑ i : Fin 22, c (Sum.inl i) * D.coefficient (Sum.inl i) a) = c (Sum.inl a) := by
    calc
      _ = c (Sum.inl a) * D.coefficient (Sum.inl a) a := by
        refine Finset.sum_eq_single a ?_ ?_
        · intro i _ hne
          rw [c22PhysicalProjective_coordinateCoefficient q i a, ite_eq_right hne.symm, mul_zero]
        · intro h
          exact (h (Finset.mem_univ a)).elim
      _ = _ := by rw [c22PhysicalProjective_coordinateCoefficient q a a, ite_eq_left rfl, mul_one]
  rw [Fintype.sum_sum_type, hCoord] at hAt
  simpa only [D, c22PhysicalProjective_fourierCoefficient] using eq_neg_of_add_eq_zero_left hAt

private theorem c22_pure_fourier_sum_eq_phase_primeEval (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ) (s : Fin 2)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) (a : ZMod 11) :
    (∑ j : Fin 22, c (Sum.inr j) * q.val ^ (j.val * a.val)) =
      q.val ^ (s.val * a.val) * fourierEval (q.val ^ (2 : ℕ)) (c22PureFourierPrimeWord c s) a := by
  classical
  let e := c22FourierParityEmbedding s
  let g (j : Fin 22) : ℂ := c (Sum.inr j) * q.val ^ (j.val * a.val)
  calc
    _ = ∑ j ∈ (Finset.univ : Finset (ZMod 11)).map e, g j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      have hz : c (Sum.inr j) = 0 := by
        by_contra hn
        obtain ⟨r, hr⟩ := c22FourierParityEmbedding_hits s j (hParity j hn)
        exact hj (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hr⟩)
      simp only [g, hz, zero_mul]
    _ = ∑ r : ZMod 11, g (e r) := by rw [Finset.sum_map]
    _ = _ := by
      unfold fourierEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      change c (Sum.inr (e r)) * q.val ^ ((2 * r.val + s.val) * a.val) =
        q.val ^ (s.val * a.val) * (c (Sum.inr (e r)) * (q.val ^ (2 : ℕ)) ^ (a.val * r.val))
      have hExp : (2 * r.val + s.val) * a.val = s.val * a.val + 2 * (a.val * r.val) := by
        rw [Nat.add_mul, Nat.mul_assoc 2 r.val a.val, Nat.mul_comm r.val a.val, Nat.add_comm]
      rw [hExp, pow_add, pow_mul q.val 2 (a.val * r.val)]
      exact mul_left_comm _ _ _

/-- Actual phase readback at the original low coordinate of each antipodal pair. -/
theorem c22AntipodalCoordinateProfile_eq_primeEval (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ) (s : Fin 2)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) (a : ZMod 11) :
    c22AntipodalCoordinateProfile c a =
      -(q.val ^ (s.val * a.val) *
          fourierEval (q.val ^ (2 : ℕ)) (c22PureFourierPrimeWord c s) a) := by
  unfold c22AntipodalCoordinateProfile
  rw [c22_coordCoeff_eq_neg_positiveFourier_sum q c hRel]
  change -(∑ j : Fin 22, c (Sum.inr j) * q.val ^ (j.val * a.val)) = _
  rw [c22_pure_fourier_sum_eq_phase_primeEval q c s hParity a]

/-- Count one coordinate support site per actual antipodal pair. -/
theorem c22Actual_pureFourierRelation_primeSupport_bound (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ) (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val) :
    12 ≤ (c22ActualFourierCoeffSupport c).card +
        (supportSites (c22AntipodalCoordinateProfile c)).card := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hN : ∃ j : Fin 22, c (Sum.inr j) ≠ 0 := by
    by_contra h
    have hz (j : Fin 22) : c (Sum.inr j) = 0 := by
      by_contra hn
      exact h ⟨j, hn⟩
    apply hc
    funext i
    cases i with
    | inl a =>
        change c (Sum.inl a) = 0
        simp only [c22_coordCoeff_eq_neg_positiveFourier_sum q c hRel a, hz,
          zero_mul, Finset.sum_const_zero, neg_zero]
    | inr j => exact hz j
  obtain ⟨j, hj⟩ := hN
  obtain ⟨r, hr⟩ := c22FourierParityEmbedding_hits s j (hParity j hj)
  have hPrimeWord : ∃ r, c22PureFourierPrimeWord c s r ≠ 0 := by
    exact ⟨r, by simpa only [c22PureFourierPrimeWord, hr] using hj⟩
  have hRoot : IsPrimitiveRoot (q.val ^ (2 : ℕ)) 11 :=
    q.property.pow_of_dvd (p := 2) (by decide) (by decide)
  have hInput : (supportSites (c22PureFourierPrimeWord c s)).card =
      (c22ActualFourierCoeffSupport c).card := by
    rw [← c22PureFourierSupport_map c s hParity, Finset.card_map]
  have hOutput : supportSites (fourierEval (q.val ^ (2 : ℕ)) (c22PureFourierPrimeWord c s)) =
      supportSites (c22AntipodalCoordinateProfile c) := by
    ext a
    simp only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and,
      c22AntipodalCoordinateProfile_eq_primeEval q c s hRel hParity a, neg_ne_zero]
    constructor
    · intro hn
      exact mul_ne_zero (pow_ne_zero _ (q.property.ne_zero (by decide : (22 : ℕ) ≠ 0))) hn
    · intro hn h0
      exact hn (by rw [h0, mul_zero])
  have h := prime_fourier_support_bound hRoot (c22PureFourierPrimeWord c s) hPrimeWord
  rw [hInput, hOutput] at h
  exact h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
