module

public import PEExactGridBracket
public import PEStoryCarrier

public section
noncomputable section

/-! # Parameters for uniform cells and rows -/

section

namespace PolylogExtractors.Mosaic

/-- Probability that a uniform `3 * a`-bit cell passes the threshold. -/
@[expose] def hitRate (a s : ℕ) := (numerator a s:ℝ) / 2^(3*a)
/-- Probability of no hits among `2^a` independent cells with hit probability `hitRate a s`. -/
@[expose] def emptyRate (a s : ℕ) := (1-hitRate a s)^(2^a)

/-- Rate bounds ensuring 200s to 400s expected empty rows in the independent grid. -/
structure Calibration (a s : ℕ) (μ π : ℝ) : Prop where
  pos : 0 < μ
  small : μ ≤ 1/2
  lower : 1 ≤ (2:ℝ)^a*μ
  upper : (2:ℝ)^a*μ ≤ a
  eq : π = (1-μ)^(2^a)
  positive : 0 < π
  half : π ≤ 1/2
  first : 200*(s:ℝ) ≤ (2:ℝ)^a*π
  last : (2:ℝ)^a*π ≤ 400*s

private theorem endpoint {a : ℕ} {μ : ℝ} (hm : μ ≤ 1)
    (large : (a:ℝ) ≤ (2:ℝ)^a*μ) : (2:ℝ)^a*(1-μ)^(2^a) ≤ 1 := by
  have h : (a:ℝ) ≤ ((2^a:ℕ):ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
  have ord : (a:ℝ) / ↑(2^a:ℕ) ≤ μ := by
    rw [div_le_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,mul_comm μ]
    exact large
  have cap := (pow_le_pow_left₀ (sub_nonneg.mpr hm) (sub_le_sub_left ord 1) (2^a:ℕ)).trans
    (Real.one_sub_div_pow_le_exp_neg h)
  refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (2:ℝ)^a)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
    ← mul_one (a:ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le a

theorem fine_calibration {a s : ℕ} (hs : 1 ≤ s) (ha : 4 ≤ a) (size : 3200*s ≤ 2^a) :
    Calibration a s (hitRate a s) (emptyRate a s) := by
  obtain ⟨n₁,n₂,lower,upper⟩ := bracket hs ha size
  have lo : 200*(s:ℝ) ≤ (2:ℝ)^a*emptyRate a s := by
    simpa only [expected,emptyRate,hitRate,Nat.cast_pow,Nat.cast_ofNat] using lower
  have hi : (2:ℝ)^a*emptyRate a s ≤ 400*s := by
    simpa only [expected,emptyRate,hitRate,Nat.cast_pow,Nat.cast_ofNat] using upper
  have sz : 3200*(s:ℝ) ≤ (2:ℝ)^a := by exact_mod_cast size
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  have pos : 0 < hitRate a s := by
    have n : 0 < numerator a s := lt_of_lt_of_le (by positivity) n₁
    unfold hitRate
    positivity
  have hm : hitRate a s < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast n₂)
  have mean : (2:ℝ)^a * hitRate a s ≤ a := by
    by_contra! big
    have h : (2:ℝ)^a * emptyRate a s ≤ 1 := endpoint hm.le big.le
    linarith only [lo,h,one]
  have twice : 2*a ≤ 2^a := by
    cases a with
    | zero => simp
    | succ j => rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := j))
  refine ⟨pos,?_,?_,mean,rfl,pow_pos (sub_pos.mpr hm) _,?_,lo,hi⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
    linarith only [mean,show 2*(a:ℝ) ≤ (2:ℝ)^a by exact_mod_cast twice]
  · rw [hitRate,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,
      mul_comm 3,pow_mul,show ((2:ℝ)^a)^3 = 2^a*(2^a)^2 by ring]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast n₁) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
  linarith only [hi,sz,one]

end PolylogExtractors.Mosaic

end

/-! ## The integer hit predicate and its cardinality -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {I J : Type} {a s : ℕ}

/-- A common initial interval in binary integer order. -/
@[expose] def fineHit (a s : ℕ) (_ : I) (_ : J) (w : Word (3*a)) : Prop :=
  number w < numerator a s

theorem fine_card (hs : 1 ≤ s) (ha : 4 ≤ a) (size : 3200*s ≤ 2^a) (i : I) (j : J) :
    (univ.filter (fineHit a s i j)).card = numerator a s := by
  have lim := (bracket hs ha size).2.1
  rw [← card_range (numerator a s)]
  refine card_bij (fun x _ => number x) ?_ ?_ ?_
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Place.inj h
  intro z hz
  have small := mem_range.mp hz
  have eq := (Place.number_word (3*a) z).trans (Nat.mod_eq_of_lt (small.trans lim))
  exact ⟨Place.word (3*a) z,mem_filter.mpr ⟨mem_univ _,eq.trans_lt small⟩,eq⟩

end PolylogExtractors.Mosaic

end

/-! ## Character tests for a row of binary words -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

/-- The row frequencies and the input rows have the same coordinates. -/
abbrev Row (J : Type) (d : ℕ) := J → Word d

variable {J : Type} [Fintype J] {d t : ℕ}

/-- Only columns with nonzero frequency contribute. -/
@[expose] def active (r : Row J d) := univ.filter fun j => r j ≠ 0

/-- Walsh character of the entire row at frequency `r`. -/
@[expose] def character (r w : Row J d) : ℝ := ∏ j, phase (r j) (w j)

theorem character_zero (w : Row J d) : character 0 w = 1 := by
  simp [character, phase, sign]

theorem character_add (r s : Row J d) :
    character (r+s) = character r * character s := by
  funext w
  simp only [character, Pi.add_apply, Fourier.add, prod_mul_distrib, Pi.mul_apply]

theorem active_add (r s : Row J d) :
    (active (r+s)).card ≤ (active r).card + (active s).card := by
  refine (card_le_card ?_).trans (card_union_le (active r) (active s))
  intro i hi
  by_cases h : r i = 0
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    simpa only [Pi.add_apply, h, zero_add] using (mem_filter.mp hi).2
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem character_mean [DecidableEq J] {r : Row J d} (hr : r ≠ 0) :
    avg (character r) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  unfold avg character
  rw [← Fintype.prod_sum (fun i x => phase (r i) x),
    prod_eq_zero (mem_univ i) (by rw [Fourier.sum_word, ite_eq_right hi]), zero_div]

/-- A dual bound for the absolute sum of the coefficients.
It is enough to test a linear functional on characters with at most t
active columns. -/
@[expose] def Spectrum (F : Row J d → ℝ) (t : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (L : (Row J d → ℝ) →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C →
    (∀ r, (active r).card ≤ t → |L (character r)| ≤ C) → |L F| ≤ B*C

variable {F G : Row J d → ℝ} {B D : ℝ} {s : ℕ}

theorem Spectrum.mono (hf : Spectrum F t B) (ht : t ≤ s) (hb : B ≤ D) :
    Spectrum F s D :=
  ⟨hf.1.trans hb, fun L C hc h =>
    (hf.2 L C hc (fun r hr => h r (hr.trans ht))).trans (mul_le_mul_of_nonneg_right hb hc)⟩

theorem Spectrum.one : Spectrum (fun _ : Row J d => 1) 0 1 := by
  refine ⟨zero_le_one, fun L C _ h => ?_⟩
  simpa only [show character (0 : Row J d) = (fun _ => 1) from funext character_zero,
    one_mul] using h 0 (by simp [active])

theorem Spectrum.sub (hf : Spectrum F t B) (hg : Spectrum G t D) :
    Spectrum (fun w => F w - G w) t (B+D) := by
  refine ⟨add_nonneg hf.1 hg.1, fun L C hc h => ?_⟩
  change |L (F - G)| ≤ _
  rw [map_sub, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf.2 L C hc h) (hg.2 L C hc h))

theorem Spectrum.scale (hf : Spectrum F t B) (a : ℝ) :
    Spectrum (fun w => a * F w) t (|a| * B) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.1, fun L C hc h => ?_⟩
  change |L (a • F)| ≤ _
  rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 L C hc h) (abs_nonneg _)

end PolylogExtractors.Mosaic

end

/-! ## Coordinate maps on binary block spaces -/

section

namespace PolylogExtractors.Amplify

local notation "𝔽" => ZMod 2

variable {ι E : Type} [AddCommGroup E] [Module 𝔽 E]

/-- Project onto the indicated blocks. -/
@[expose] def mask [DecidableEq ι] (E : Type) [AddCommGroup E] [Module 𝔽 E] (I : Finset ι) :
    (ι → E) →ₗ[𝔽] (ι → E) where
  toFun x i := if i ∈ I then x i else 0
  map_add' x y := by funext i; by_cases h : i ∈ I <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ I <;> simp [h]

/-- Act separately on each block. -/
@[expose] def diagonal (u : ι → E →ₗ[𝔽] E) : (ι → E) →ₗ[𝔽] (ι → E) where
  toFun x i := u i (x i)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

end PolylogExtractors.Amplify

end

/-! ## Rank cost for matching scalar multiplications -/

section

namespace PolylogExtractors.Amplify

open Module
local notation "𝔽" => ZMod 2

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Module 𝔽 E]

/-- Multiplication by a field element is additive, hence binary linear. -/
@[expose] def mateScalar (E : Type) [AddCommGroup E] [Module K E] [Module 𝔽 E] (z : K) :
    E →ₗ[𝔽] E :=
  (LinearMap.lsmul K E z).toAddMonoidHom.toZModLinearMap 2

theorem mateScalar_apply (z : K) (x : E) : mateScalar E z x = z • x := rfl

variable (U : E ≃ₗ[𝔽] E)

/-- Defect of the intertwining identity at a pair of scalars. -/
@[expose] def mateError (z z' : K) : E →ₗ[𝔽] E :=
  U.toLinearMap.comp (mateScalar E z) - (mateScalar E z').comp U.toLinearMap

theorem mateError_apply (z z' : K) (x : E) :
    mateError U z z' x = U (z • x) - z' • U x := rfl

/-- Binary rank of the defect. -/
@[expose] def mateCost (z z' : K) : ℕ := Six.rk (mateError U z z')

theorem mateCost_zero : mateCost U (0 : K) 0 = 0 := by
  have h : mateError U (0 : K) 0 = 0 := by
    ext x
    rw [mateError_apply]
    simp
  rw [mateCost, h, Six.rk, LinearMap.range_zero, finrank_bot]

theorem mateCost_one : mateCost U (1 : K) 1 = 0 := by
  have h : mateError U (1 : K) 1 = 0 := by
    ext x
    simp [mateError_apply]
  rw [mateCost, h, Six.rk, LinearMap.range_zero, finrank_bot]

variable [FiniteDimensional 𝔽 E]

theorem mateCost_add (a a' b b' : K) :
    mateCost U (a + b) (a' + b') ≤ mateCost U a a' + mateCost U b b' := by
  have h : mateError U (a + b) (a' + b') = mateError U a a' + mateError U b b' := by
    ext x
    simp only [LinearMap.add_apply, mateError_apply, add_smul, map_add]
    abel
  rw [mateCost, h]
  exact Six.rk_add _ _

theorem mateCost_sub (a a' b b' : K) :
    mateCost U (a - b) (a' - b') ≤ mateCost U a a' + mateCost U b b' := by
  have h : mateError U (a - b) (a' - b') = mateError U a a' - mateError U b b' := by
    ext x
    simp only [LinearMap.sub_apply, mateError_apply, sub_smul, map_sub]
    abel
  rw [mateCost, h]
  exact Six.rk_sub _ _

theorem mateCost_mul (a a' b b' : K) :
    mateCost U (a * b) (a' * b') ≤ mateCost U a a' + mateCost U b b' := by
  have h : mateError U (a * b) (a' * b') =
      (mateError U a a').comp (mateScalar E b) + (mateScalar E a').comp (mateError U b b') := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, mateError_apply, mateScalar_apply,
      mul_smul, smul_sub, sub_add_sub_cancel]
  rw [mateCost, h]
  exact (Six.rk_add _ _).trans (Nat.add_le_add (Six.rk_comp_left _ _) (Six.rk_comp_right _ _))

/-- Clear the denominator on the right of the defect map without changing its rank. -/
theorem mateCost_div (a a' : K) {b b' : K} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    mateCost U (a / b) (a' / b') ≤ mateCost U a a' + mateCost U b b' := by
  have onto : Function.Surjective (mateScalar E b) := fun x => ⟨b⁻¹ • x, smul_inv_smul₀ hb x⟩
  have h : (mateError U (a / b) (a' / b')).comp (mateScalar E b) =
      mateError U a a' - (mateScalar E (a' / b')).comp (mateError U b b') := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, mateError_apply, mateScalar_apply,
      smul_sub, ← mul_smul, div_mul_cancel₀ _ hb, div_mul_cancel₀ _ hb', sub_sub_sub_cancel_right]
  rw [mateCost, ← Six.rk_comp_surj _ onto, h]
  exact (Six.rk_sub _ _).trans (Nat.add_le_add_left (Six.rk_comp_right _ _) _)

theorem mateCost_left_unique {a b c : K}
    (h : mateCost U a c + mateCost U b c < finrank 𝔽 E) : a = b := by
  by_contra hn
  have p := mateCost_sub U a c b c
  rw [sub_self] at p
  have inj : Function.Injective (mateError U (a - b) 0) := by
    intro x y he
    simp only [mateError_apply, zero_smul, sub_zero] at he
    exact smul_right_injective E (sub_ne_zero.mpr hn) (U.injective he)
  rw [mateCost, Six.rk, LinearMap.finrank_range_of_inj inj] at p
  exact h.not_ge p

theorem mateCost_right_unique {a b c : K}
    (h : mateCost U c a + mateCost U c b < finrank 𝔽 E) : a = b := by
  by_contra hn
  have p := mateCost_sub U c a c b
  rw [sub_self] at p
  have inj : Function.Injective (mateError U 0 (a - b)) := by
    intro x y he
    simp only [mateError_apply, zero_smul, map_zero, zero_sub, neg_inj] at he
    exact U.injective (smul_right_injective E (sub_ne_zero.mpr hn) he)
  rw [mateCost, Six.rk, LinearMap.finrank_range_of_inj inj] at p
  exact h.not_ge p

end PolylogExtractors.Amplify

end
