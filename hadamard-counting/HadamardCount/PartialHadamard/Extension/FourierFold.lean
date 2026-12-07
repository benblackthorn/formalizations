/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.FourierDetection
import HadamardCount.PartialHadamard.Extension.FourierPeriod
import HadamardCount.PartialHadamard.Extension.FoldDigits
public import HadamardCount.PartialHadamard.Extension.FoldDoubleBox
import HadamardCount.PartialHadamard.Survival.VoronoiPhase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Step 1 of the proof of Lemma 4.2: folding onto `𝓕_k`

For `k ≥ 1`, the cube `[-π, π]^k` splits into `4^k` boxes of side `π/2`. The boxes fall into
two parity classes for the period lattice `(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`. The integral
of a continuous function with these periods over the cube is `4^k / 2` times its integral
over the fundamental domain `𝓕_k`.

For a sign matrix `A` with `4 ∣ n`, a designated row of sum `n` and all other rows of sum
zero, the fold gives
`2^(-n) ∑_{Ax=0} e^(x·v) = (1/2)(2/π)^k ∫_{𝓕_k} Re ∏_j cos(c_j · θ - i v_j) dθ`.
The sum runs over sign vectors `x`.
If `(300 √(k/n))² ≤ 1`, the integral splits over the major, inner and outer regions
(`extension_mass_regions`).
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal Pointwise Function HadamardCount.PartialHadamard

private noncomputable def stepLength : ℝ := Real.pi/2

private theorem stepLength_pos : 0 < stepLength :=
  div_pos Real.pi_pos (by norm_num)

private noncomputable def quarterBox (k : ℕ) (b : ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ => Set.Ico b (b+stepLength)

private noncomputable def digitShift {k : ℕ} (d : Fin k → Fin 4) : Fin k → ℝ :=
  fun i => stepLength * ((d i).val : ℝ)

private noncomputable def oddJump {k : ℕ} (i₀ : Fin k) : Fin k → ℝ :=
  fun i => if i=i₀ then stepLength else 0

private noncomputable def digitCell {k : ℕ} (b : ℝ) (d : Fin k → Fin 4) :
    Set (Fin k → ℝ) :=
  (fun x => digitShift d + x) '' quarterBox k b

private theorem digitCell_mem {k : ℕ} (b : ℝ) (d : Fin k → Fin 4) (x : Fin k → ℝ) :
    x ∈ digitCell b d ↔
      ∀ i, b+stepLength*((d i).val : ℝ) ≤ x i ∧
        x i < b + stepLength * ((d i).val+1 : ℝ) := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := hy i (Set.mem_univ _)
    change b ≤ y i ∧ y i < b+stepLength at h
    change _ ≤ stepLength*((d i).val : ℝ)+y i ∧
      stepLength*((d i).val : ℝ)+y i < _
    constructor <;> linarith [h.1, h.2]
  · intro h
    refine ⟨x-digitShift d, ?_, by abel_nf⟩
    intro i hi
    change b ≤ x i - stepLength*((d i).val : ℝ) ∧
      x i - stepLength*((d i).val : ℝ) < b+stepLength
    constructor <;> linarith [(h i).1, (h i).2]

private theorem digitCells_cover {k : ℕ} (b : ℝ) :
    (⋃ d : Fin k → Fin 4, digitCell b d) =
      Set.univ.pi (fun _ => Set.Ico b (b+4*stepLength)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
    intro i hi
    have hd₁ := (digitCell_mem b d x).1 hd i
    have hd₂ : (0 : ℝ) ≤ ((d i).val : ℝ) := by positivity
    have hd₃ : ((d i).val : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt (d i).isLt
    exact ⟨by linarith [mul_nonneg stepLength_pos.le hd₂],
      hd₁.2.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hd₃ stepLength_pos.le])⟩
  · intro hx
    have he (i : Fin k) : ∃ e : Fin 4,
        b+stepLength*(e.val : ℝ) ≤ x i ∧
          x i < b+stepLength*(e.val+1 : ℝ) := by
      have h := hx i (Set.mem_univ _)
      change b ≤ x i ∧ x i < b+4*stepLength at h
      by_cases h₁ : x i < b+stepLength
      · refine ⟨0, ?_⟩
        norm_num
        exact ⟨h.1, h₁⟩
      by_cases h₂ : x i < b+2*stepLength
      · refine ⟨1, ?_⟩
        norm_num
        constructor <;> linarith
      by_cases h₃ : x i < b+3*stepLength
      · refine ⟨2, ?_⟩
        norm_num
        constructor <;> linarith
      · refine ⟨3, ?_⟩
        norm_num
        constructor <;> linarith
    choose d hd using he
    exact Set.mem_iUnion.mpr ⟨d, (digitCell_mem b d x).2 hd⟩

private theorem digitCells_disjoint {k : ℕ} (b : ℝ) :
    Pairwise (Disjoint on fun d : Fin k → Fin 4 => digitCell b d) := by
  intro d e hde
  apply Set.disjoint_left.mpr
  intro x hd he
  apply hde
  funext i
  by_contra! h
  have hd' := (digitCell_mem b d x).1 hd i
  have he' := (digitCell_mem b e x).1 he i
  rcases lt_or_gt_of_ne (show (d i).val ≠ (e i).val from fun heq => h (Fin.ext heq))
    with hlt | hgt
  · have hc : ((d i).val : ℝ)+1 ≤ ((e i).val : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt hlt
    have hMul := mul_le_mul_of_nonneg_left hc stepLength_pos.le
    linarith [hd'.2, he'.1]
  · have hc : ((e i).val : ℝ)+1 ≤ ((d i).val : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt hgt
    have hMul := mul_le_mul_of_nonneg_left hc stepLength_pos.le
    linarith [he'.2, hd'.1]

private theorem digitCell_measurable {k : ℕ} (b : ℝ) (d : Fin k → Fin 4) :
    MeasurableSet (digitCell b d) := by
  have he : digitCell b d =
      Set.univ.pi (fun i => Set.Ico (b+stepLength*((d i).val : ℝ))
        (b+stepLength*((d i).val+1 : ℝ))) := by
    ext x
    rw [digitCell_mem]
    simp
  rw [he]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

private theorem digitShift_even_mem {k : ℕ} (d : Fin k → Fin 4)
    (h : Even (∑ i, (d i).val)) : digitShift d ∈ evenLattice k := by
  refine ⟨fun i => ((d i).val : ℤ), ?_, ?_⟩
  · change Even (∑ i, ((d i).val : ℤ))
    exact_mod_cast h
  · ext i
    simp [scaleIntegerVectors, digitShift, stepLength]

private theorem digitShift_odd_sub_mem {k : ℕ} (i₀ : Fin k) (d : Fin k → Fin 4)
    (h : ¬Even (∑ i, (d i).val)) : digitShift d-oddJump i₀ ∈ evenLattice k := by
  have h' : ¬Even (∑ i, ((d i).val : ℤ)) := by exact_mod_cast h
  obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp h'
  refine ⟨fun i => ((d i).val : ℤ)-(if i=i₀ then 1 else 0), ?_, ?_⟩
  · change Even (∑ i, (((d i).val : ℤ)-(if i=i₀ then 1 else 0)))
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hr]
    exact ⟨r, by ring⟩
  · ext i
    by_cases hi : i=i₀
    · simp [scaleIntegerVectors, digitShift, oddJump, stepLength, hi]
      ring
    · simp [scaleIntegerVectors, digitShift, oddJump, stepLength, hi]

private theorem doubleBox_union {k : ℕ} (i₀ : Fin k) (b : ℝ) :
    doubleBox i₀ b =
      quarterBox k b ∪ ((fun x => oddJump i₀ + x) '' quarterBox k b) := by
  classical
  ext x
  constructor
  · intro hx
    change ∀ i ∈ (Set.univ : Set (Fin k)), _ at hx
    by_cases h : x i₀ < b+stepLength
    · left
      intro i hi
      have hi' := hx i hi
      by_cases hij : i=i₀
      · subst i
        exact ⟨hi'.1, h⟩
      · simpa [doubleBox, hij, stepLength] using hi'
    · right
      refine ⟨x-oddJump i₀, ?_, by abel_nf⟩
      intro i hi
      have hi' := hx i hi
      by_cases hij : i=i₀
      · subst i
        have hu : x i₀ < b+2*stepLength := by
          have hh : x i₀ < b+(if i₀=i₀ then (2:ℝ) else 1)*stepLength := hi'.2
          simpa using hh
        change b ≤ x i₀-oddJump i₀ i₀ ∧ x i₀-oddJump i₀ i₀ < b+stepLength
        have he : oddJump i₀ i₀ = stepLength := by simp [oddJump]
        rw [he]
        exact ⟨by linarith [not_lt.mp h], by linarith⟩
      · simpa [oddJump, hij, stepLength] using hi'
  · intro h i hi
    rcases h with hx | ⟨y, hy, rfl⟩
    · have hq : b ≤ x i ∧ x i < b+stepLength := hx i hi
      change b ≤ x i ∧ x i < b+(if i=i₀ then (2:ℝ) else 1)*stepLength
      by_cases hij : i=i₀
      · rw [ite_eq_left hij]
        exact ⟨hq.1, by linarith [stepLength_pos, hq.2]⟩
      · simpa [hij] using hq
    · have hy' : b ≤ y i ∧ y i < b+stepLength := hy i hi
      change b ≤ oddJump i₀ i + y i ∧
        oddJump i₀ i + y i < b+(if i=i₀ then (2:ℝ) else 1)*stepLength
      by_cases hij : i=i₀
      · rw [oddJump, ite_eq_left hij, ite_eq_left hij]
        exact ⟨by linarith [hy'.1, stepLength_pos], by linarith [hy'.2]⟩
      · simpa [oddJump, hij] using hy'

private theorem doubleBox_parts_disjoint {k : ℕ} (i₀ : Fin k) (b : ℝ) :
    Disjoint (quarterBox k b) ((fun x => oddJump i₀ + x) '' quarterBox k b) := by
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y, hy, rfl⟩
  have hx' := (hx i₀ (Set.mem_univ _)).2
  have hy' := (hy i₀ (Set.mem_univ _)).1
  change oddJump i₀ i₀ + y i₀ < b+stepLength at hx'
  simp [oddJump] at hx'
  linarith

private theorem torus_rect_integral {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    (∫ x, f x ∂torusMeasure k) =
    ∫ x in Set.univ.pi (fun _ : Fin k => Set.Ico (-Real.pi) (-Real.pi+4*stepLength)), f x := by
  have hI : -Real.pi+4*stepLength = Real.pi := by unfold stepLength; ring
  rw [hI]
  unfold torusMeasure torusCoordinateMeasure
  have he :
      Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) =
        (volume : Measure (Fin k → ℝ)).restrict
          (Set.univ.pi (fun _ : Fin k => Set.Ico (-Real.pi) Real.pi)) := by
    rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k =>
        (volume : Measure ℝ)) from rfl]
    rw [Measure.restrict_pi_pi]
    congr 1
    funext i
    exact (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
  rw [he]

/-- For `k ≥ 1` and a continuous `f` with the periods of the period lattice, the integral over
`[-π, π]^k` is `(4^k / 2) ∫_{𝓕_k} f`. -/
theorem torus_integral_eq_voronoi {k : ℕ} (i₀ : Fin k)
    (f : (Fin k → ℝ) → ℂ) (hf : Continuous f)
    (hperiod : ∀ g : evenLattice k, ∀ x, f ((g : Fin k → ℝ)+x)=f x) :
    (∫ x, f x ∂torusMeasure k) =
      ((4 : ℂ)^k / 2) * ∫ x in voronoiCell k, f x := by
  classical
  let b := -Real.pi
  let V := voronoiCell k
  let Q := quarterBox k b
  let J := ∫ x in Q, f x
  let Q' : Set (Fin k → ℝ) := (fun x => oddJump i₀+x) '' Q
  let J' := ∫ x in Q', f x
  let box : Set (Fin k → ℝ) := Set.univ.pi (fun _ =>
    Set.Icc b (b+4*stepLength))
  have hb : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hI (d : Fin k → Fin 4) : IntegrableOn f (digitCell b d) := by
    apply (hf.continuousOn.integrableOn_compact hb).mono_set
    intro x hx i hi
    have hd := (digitCell_mem b d x).1 hx i
    have hd' : ((d i).val : ℝ)+1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt (d i).isLt
    exact ⟨by linarith [hd.1, mul_nonneg stepLength_pos.le (by
      positivity : 0 ≤ ((d i).val:ℝ))],
      hd.2.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hd' stepLength_pos.le])⟩
  have hshift (u : Fin k → ℝ) :
      (∫ x in ((fun y => u+y) '' Q), f x) = ∫ x in Q, f (u+x) :=
    (measurePreserving_add_left volume u).setIntegral_image_emb
      (MeasurableEquiv.addLeft u).measurableEmbedding f Q
  have hCell (d : Fin k → Fin 4) :
      (∫ x in digitCell b d, f x) = if Even (∑ i, (d i).val) then J else J' := by
    rw [digitCell, hshift]
    by_cases h : Even (∑ i, (d i).val)
    · rw [ite_eq_left h]
      unfold J
      exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
        (fun x hx => hperiod ⟨digitShift d, digitShift_even_mem d h⟩ x)
    · rw [ite_eq_right h]
      unfold J' Q'
      rw [hshift]
      exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
        (fun x hx => by
          have hh := hperiod ⟨digitShift d-oddJump i₀,
            digitShift_odd_sub_mem i₀ d h⟩ (oddJump i₀+x)
          change f ((digitShift d-oddJump i₀)+(oddJump i₀+x)) = f (oddJump i₀+x) at hh
          rwa [show (digitShift d-oddJump i₀)+(oddJump i₀+x)=digitShift d+x by abel] at hh)
  have hpair : J+J' = ∫ x in doubleBox i₀ b, f x := by
    rw [doubleBox_union]
    symm
    apply setIntegral_union (doubleBox_parts_disjoint i₀ b)
    · exact (MeasurableEquiv.addLeft (oddJump i₀)).measurableSet_image.mpr
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    · apply (hf.continuousOn.integrableOn_compact hb).mono_set
      intro x hx i hi
      have hxi := hx i hi
      exact ⟨hxi.1, hxi.2.le.trans (by linarith [stepLength_pos])⟩
    · apply (hf.continuousOn.integrableOn_compact hb).mono_set
      rintro _ ⟨x, hx, rfl⟩ i hi
      have hxi := hx i hi
      by_cases h : i=i₀
      · change b ≤ oddJump i₀ i + x i ∧ oddJump i₀ i + x i ≤ b+4*stepLength
        simp only [oddJump, ite_eq_left h]
        exact ⟨by linarith [hxi.1, stepLength_pos], by linarith [hxi.2, stepLength_pos]⟩
      · change b ≤ oddJump i₀ i + x i ∧ oddJump i₀ i + x i ≤ b+4*stepLength
        simp only [oddJump, ite_eq_right h, zero_add]
        exact ⟨hxi.1, by linarith [hxi.2, stepLength_pos]⟩
  have hFD := (doubleBox_isAddFundamentalDomain i₀ b).setIntegral_eq
    (voronoiCell_isAddFundamentalDomain k) hperiod
  let E := (Finset.univ : Finset (Fin k → Fin 4)).filter (fun d => Even (∑ i, (d i).val))
  let O := (Finset.univ : Finset (Fin k → Fin 4)).filter (fun d => ¬Even (∑ i, (d i).val))
  have hsumCard : E.card+O.card=4^k := by
    simpa only [E, O, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin 4)))
        (fun d => Even (∑ i, (d i).val)))
  have he : 2*E.card=4^k := evenDigits_card_times_two i₀
  have ho : O.card=E.card := by omega
  have he' : (E.card : ℂ) = (4:ℂ)^k/2 := by
    apply (eq_div_iff (by norm_num)).2
    exact_mod_cast (by simpa [mul_comm] using he : E.card*2=4^k)
  rw [torus_rect_integral f, ← digitCells_cover b]
  rw [integral_iUnion_fintype (digitCell_measurable b) (digitCells_disjoint b) hI]
  simp_rw [hCell]
  have hsplit :
      (∑ d : Fin k → Fin 4, if Even (∑ i, (d i).val) then J else J') =
        (E.card : ℂ)*J+(O.card : ℂ)*J' := by
    have hh (d : Fin k → Fin 4) :
        (if Even (∑ i, (d i).val) then J else J') =
          (if Even (∑ i, (d i).val) then J else 0) +
          (if ¬Even (∑ i, (d i).val) then J' else 0) := by
      by_cases hD : Even (∑ i, (d i).val) <;> simp [hD]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [E, O, nsmul_eq_mul]
  rw [hsplit, ho, ← mul_add, hpair, hFD, he']

/-- The folded Fourier formula of Step 1 of the proof of Lemma 4.2: for a sign matrix whose
row `i₀` sums to `n` and whose other rows sum to `0`, with `4 ∣ n`,
`2^(-n) ∑_{Ax=0} e^(x·v) = (1/2)(2/π)^k ∫_{𝓕_k} Re ∏_j cos(c_j · θ - i v_j) dθ`. -/
theorem extension_mass_voronoi {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (i₀ : Fin k) (hn : 4 ∣ n)
    (hSign : IsSignMatrix k n A)
    (hRows : ∀ i, ∑ j, A i j = if i=i₀ then (n : ℤ) else 0)
    (v : Fin n → ℝ) :
    extensionMass A v = foldFactor k * regionIntegral A v
      (voronoiCell k) := by
  classical
  let f := tiltIntegrand A v
  have hc : Continuous f := by
    change Continuous (fun θ => tiltIntegrand A v θ)
    unfold tiltIntegrand columnPhase
    fun_prop
  have hp (g : evenLattice k) (x : Fin k → ℝ) :
      f ((g : Fin k → ℝ)+x)=f x := by
    obtain ⟨m, hm, hv⟩ := g.property
    have hh := tilt_even_lattice_period A i₀ hSign hRows hn m hm v x
    change f (fun i => x i + (Real.pi/2)*(m i : ℝ)) = f x at hh
    rw [← hv]
    have he : scaleIntegerVectors (Real.pi/2) m+x =
        (fun i => x i + (Real.pi/2)*(m i : ℝ)) := by
      funext i
      exact add_comm _ _
    rw [he]
    exact hh
  have h := (fullTorus_detection A v).symm.trans
    (torus_integral_eq_voronoi i₀ f hc hp)
  have hint : IntegrableOn f (voronoiCell k) := by
    let B : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (-(Real.pi/2)) (Real.pi/2))
    apply (hc.continuousOn.integrableOn_compact (K := B)
      (isCompact_univ_pi (fun _ => isCompact_Icc))).mono_set
    intro x hx i hi
    exact abs_le.mp (voronoiCell_coordinate_bound hx i)
  have hReal := congrArg Complex.re h
  rw [show ((2:ℂ)*Complex.ofReal Real.pi)^k = Complex.ofReal ((2*Real.pi)^k) by simp,
    show (4:ℂ)^k/2 = Complex.ofReal (((4:ℝ)^k)/2) by simp] at hReal
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hReal
  have hre : (∫ x in voronoiCell k, f x).re =
      regionIntegral A v (voronoiCell k) := by
    exact (integral_re hint).symm
  rw [hre] at hReal
  have hpos : 0 < (2*Real.pi)^k := pow_pos (by positivity) _
  have hp' : (2*Real.pi)^k*(2/Real.pi)^k = (4:ℝ)^k := by
    rw [← mul_pow]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  have hscale : (2*Real.pi)^k*foldFactor k = (4:ℝ)^k/2 := by
    unfold foldFactor
    calc
      _ = ((2*Real.pi)^k*(2/Real.pi)^k)/2 := by ring
      _ = _ := by rw [hp']
  apply (mul_left_cancel₀ hpos.ne')
  rw [hReal, ← mul_assoc, hscale]

/-- The same formula with the integral over `𝓕_k` split into the major region, the inner
region and the outer region, when `300² k / n ≤ 1`. -/
theorem extension_mass_regions {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ)
    (i₀ : Fin k) (hn : 4 ∣ n)
    (hSign : IsSignMatrix k n A)
    (hRows : ∀ i, ∑ j, A i j = if i=i₀ then (n : ℤ) else 0)
    (hR : (300 * Real.sqrt ((k : ℝ)/(n : ℝ)))^2 ≤ 1)
    (v : Fin n → ℝ) :
    extensionMass A v = foldFactor k * (
      regionIntegral A v (majorRegion A) +
      regionIntegral A v (rkBall k n \ majorRegion A) +
      regionIntegral A v (voronoiCell k \ rkBall k n)) := by
  rw [extension_mass_voronoi A i₀ hn hSign hRows v,
    voronoiCell_integral_split A v hR]

end HadamardCount.PartialHadamard
