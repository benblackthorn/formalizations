module

public import PEChamberMass
import WMultiTest

public section
noncomputable section

/-! # A repetition scale independent of the ambient dimension -/

section

open Classical

namespace PolylogExtractors.Amplify

open ApproximateDuality

private theorem charge {c : ℝ} {D : ℕ} (hc : 0 < c)
    (hD : 4/c ≤ D) (m ℓ p : ℕ) :
    (m:ℝ) / ((D*(ℓ+1)^2:ℕ):ℝ) + m / ((D*(ℓ+1)^2:ℕ):ℝ) +
        ((p:ℝ)^2 - c*m/((ℓ:ℝ)+1)^2) ≤
      (p:ℝ)^2 - (c/2)*m/((ℓ:ℝ)+1)^2 := by
  have hd : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  rw [div_le_iff₀' hc] at hD
  push_cast
  rw [← div_div]
  have h : (m:ℝ)/D + m/D ≤ c/2*m := by
    rw [← add_div, div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) m)]
  have ht := div_le_div_of_nonneg_right h (sq_nonneg ((ℓ:ℝ)+1))
  rw [add_div] at ht
  have ht' : (c/2*m)/((ℓ:ℝ)+1)^2 = (c*m/((ℓ:ℝ)+1)^2)/2 := by ring
  rw [ht'] at ht ⊢
  linarith

/-- At fixed slope, `O(log(2(ℓ+1)))` repetitions suffice for probabilistic rank `2^ℓ`.
    In particular `ℓ = 0` costs a constant. -/
theorem soft_power :
    ∃ (c A : ℝ) (D : ℕ), 0 < c ∧ 0 < A ∧ 1 ≤ D ∧
    ∀ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (m ℓ p : ℕ) (α : ℝ)
      (μ : X → ℝ) (ν : Y → ℝ) (a : X → Word m) (b : Y → Word m)
      (u : X → ℝ) (v : Y → ℝ) (F : X → Y → ℝ),
    1 ≤ m → 0 < α → α ≤ 1 → Even p →
    A * Real.logb 2 (2*((D*(ℓ+1)^2:ℕ):ℝ)) / α ≤ p →
    Source μ 0 → Source ν 0 → Spread μ a α → Spread ν b α →
    Weight u → Weight v → Test F ℓ →
    |∑ x, ∑ y, μ x * ν y * u x * v y * F x y * phase (a x) (b y)| ^ (p^2) ≤
      4 * (2:ℝ) ^ ((p:ℝ)^2 - c*m/((ℓ:ℝ)+1)^2) := by
  obtain ⟨C,hC,hD⟩ := Flat.fractional
  obtain ⟨c,hc,hW⟩ := WalshRank.Product.sum_test
  let D := ⌈4/c⌉₊
  have hpos : 1 ≤ D := Nat.ceil_pos.mpr (by positivity)
  refine ⟨c/2, C, D, by positivity, hC, hpos, ?_⟩
  intro X Y _ _ m ℓ p α μ ν a b u v F hm hα hα' he hp
    hμ hν ha hb hu hv hF
  let N := D*(ℓ+1)^2
  have hn : 1 ≤ N := by unfold N; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨hp', h⟩ := hD N m p α hn hα hα' hp
  have hr : 1 ≤ (2:ℕ)^ℓ := Nat.one_le_pow _ _ (by decide)
  have hlog : WalshRank.logSize (2^ℓ) = ℓ + (1:ℝ) := by
    unfold WalshRank.logSize
    push_cast
    change bits (2 * (2:ℝ)^ℓ) = _
    rw [bits_mul (by norm_num) (by positivity), bits_two, bits_two_pow, add_comm]
  have hd : 0 < (2:ℝ)^((m:ℝ)/N) := by positivity
  have q := hW m p (2^ℓ) X Y μ ν a b _ _ F u v hm hp' he hr hμ.1 hμ.2.1 hν.1
    hν.2.1 hd hd (h X _ μ a hμ ha) (h Y _ ν b hν hb) hF.1 hF.2 hu hv
  rw [hlog, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at q
  simp only [Fourier.walsh_eq]
  exact q.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (charge (D := D) hc (Nat.le_ceil _) m ℓ p)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))

end PolylogExtractors.Amplify

end

/-! ## Correlation at high rank without paying for the ambient dimension -/

section

namespace PolylogExtractors.Amplify

/-- The even moment covers the logarithmic repetition threshold at slope 1/(20T). -/
private theorem moment {A : ℝ} {K : ℕ} (hA : 0 < A) (hK : 10*A ≤ K) (N T : ℕ) :
    A * Real.logb 2 (2*N:ℝ) / (1/(20*(T:ℝ))) ≤ ((2*(K*T*scale N):ℕ):ℝ) := by
  have hlog : Real.logb 2 (2*N:ℝ) ≤ scale N := by
    unfold scale
    rw [← Real.natCeil_logb_natCast]
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by norm_num))
  rw [div_div_eq_mul_div, div_one]
  push_cast
  calc
    _ ≤ A * scale N * (20 * T) := by gcongr
    _ = 2 * (10*A*T*scale N) := by ring
    _ ≤ _ := by gcongr

/-- The dimension pays for the square of the moment and the rank of the test. -/
private theorem dimension {c : ℝ} {K C N m ℓ h T : ℕ} (hc : 0 < c)
    (hC : 4*(2*(K:ℝ))^2 / c ≤ C) (hh : 1 ≤ h)
    (hm : C*h*T^2*(scale N)^2*(ℓ+1)^2 ≤ m) :
    ((h:ℝ)+3)*((ℓ:ℝ)+1)^2*((2*(K*T*scale N):ℕ):ℝ)^2 ≤ c*m := by
  rw [div_le_iff₀' hc] at hC
  have hh' : (h:ℝ)+3 ≤ 4*h := by exact_mod_cast (show h+3 ≤ 4*h by omega)
  have hm' : (C:ℝ)*h*(T:ℝ)^2*(scale N:ℝ)^2*((ℓ:ℝ)+1)^2 ≤ m := by exact_mod_cast hm
  push_cast
  calc
    _ ≤ 4*(h:ℝ)*((ℓ:ℝ)+1)^2*(2*((K:ℝ)*T*scale N))^2 := by gcongr
    _ = 4*(2*(K:ℝ))^2*h*(T:ℝ)^2*(scale N:ℝ)^2*((ℓ:ℝ)+1)^2 := by ring
    _ ≤ c*C*h*(T:ℝ)^2*(scale N:ℝ)^2*((ℓ:ℝ)+1)^2 := by gcongr
    _ = c*((C:ℝ)*h*(T:ℝ)^2*(scale N:ℝ)^2*((ℓ:ℝ)+1)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' hc.le

/-- Above the dimension threshold, every weighted test has correlation at most 2^(-h). -/
theorem soft_high : ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ m ℓ h T : ℕ,
    1 ≤ T → 1 ≤ h → C*h*T^2*(scale (D*(ℓ+1)^2))^2*(ℓ+1)^2 ≤ m →
    ∀ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : X → ℝ) (ν : Y → ℝ)
      (a : X → Word m) (b : Y → Word m) (u : X → ℝ) (v : Y → ℝ) (F : X → Y → ℝ),
    Source μ 0 → Source ν 0 → Spread μ a (1/(20*(T:ℝ))) → Spread ν b (1/(20*(T:ℝ))) →
    Weight u → Weight v → Test F ℓ →
    |∑ x, ∑ y, μ x * ν y * u x * v y * F x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^h := by
  obtain ⟨c,A,D,hc,hA,hD,hs⟩ := soft_power
  let K := ⌈10*A⌉₊
  let C := ⌈4*(2*(K:ℝ))^2 / c⌉₊
  have hK : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have hC : 1 ≤ C := Nat.ceil_pos.mpr (by positivity)
  refine ⟨C,D,hC,hD,?_⟩
  intro m ℓ h T hT hh hsize X Y _ _ μ ν a b u v F hμ hν ha hb hu hv hF
  let N := D*(ℓ+1)^2
  have hscale : 1 ≤ scale N := by unfold scale; omega
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hsize
  have hp : 2 ≤ 2*(K*T*scale N) := Nat.le_mul_of_pos_right 2 (by positivity)
  have hα : 1/(20*(T:ℝ)) ≤ 1 :=
    div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ 20*T by omega))
  have bound := hs X Y _ _ m ℓ (2*(K*T*scale N)) _ μ ν a b u v F hm
    (by positivity) hα (even_two.mul_right _) (moment hA (Nat.le_ceil _) N T)
    hμ hν ha hb hu hv hF
  exact (Boxes.criterion hp bound (dimension hc (Nat.le_ceil _) hh hsize)).trans
    (half_le_self (by positivity))

end PolylogExtractors.Amplify

end

/-! ## Correlation for bilinear forms of large rank -/

section

namespace PolylogExtractors.Amplify

open Thick

theorem weight_mul {X : Type} {u v : X → ℝ} (hu : Weight u) (hv : Weight v) :
    Weight (fun x => u x * v x) := by
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hv x)).trans (hu x)

/-- The two quotient maps preserve spread. Separate factors on the support
of the product law can be absorbed into the test weights. -/
theorem soft_large : ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ s t ℓ h T : ℕ,
    1 ≤ T → 1 ≤ h →
    ∀ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : X → ℝ) (ν : Y → ℝ)
      (a : X → Word s) (b : Y → Word t),
    Source μ 0 → Source ν 0 → Spread μ a (1/(20*(T:ℝ))) → Spread ν b (1/(20*(T:ℝ))) →
    ∀ B : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2,
    C*h*T^2*(scale (D*(ℓ+1)^2))^2*(ℓ+1)^2 ≤ rank B →
    ∀ M : X → Y → ℝ,
    (∃ (u : X → ℝ) (v : Y → ℝ), Weight u ∧ Weight v ∧
      ∀ x y, 0 < μ x → 0 < ν y → M x y = u x * v y * sign (B (a x) (b y) = 0)) →
    ∀ F : X → Y → ℝ, Test F ℓ → ∀ (u' : X → ℝ) (v' : Y → ℝ), Weight u' → Weight v' →
    |∑ x, ∑ y, μ x * ν y * u' x * v' y * F x y * M x y| ≤ 1/(2:ℝ)^h := by
  obtain ⟨C, D, hC, hD, bound⟩ := soft_high
  refine ⟨C, D, hC, hD, ?_⟩
  intro s t ℓ h T hT hh X Y _ _ μ ν a b hμ hν ha hb B hr M hM F hF u' v' hu' hv'
  obtain ⟨u, v, hu, hv, hM⟩ := hM
  obtain ⟨f, g, hf, hg, hB⟩ := bilinear_factor B
  have ha' := Boxes.project (p := ⟨μ, hμ.1, hμ.2.1⟩) ha f hf
  have hb' := Boxes.project (p := ⟨ν, hν.1, hν.2.1⟩) hb g hg
  have est := bound (rank B) ℓ h T hT hh hr
    X Y _ _ μ ν _ _ _ _ F hμ hν ha' hb' (weight_mul hu' hu) (weight_mul hv' hv) hF
  refine le_of_eq_of_le (congrArg abs ?_) est
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases (hμ.1 x).eq_or_lt with hx | hx
  · simp only [← hx, zero_mul]
  rcases (hν.1 y).eq_or_lt with hy | hy
  · simp only [← hy, mul_zero, zero_mul]
  have he : sign (B (a x) (b y) = 0) = phase (f (a x)) (g (b y)) := by
    rw [hB, Fourier.swap]
    rfl
  rw [hM x y hx hy, he]
  ac_rfl

end PolylogExtractors.Amplify

end

/-! ## The unweighted rank threshold on one pair of pieces -/

section

namespace PolylogExtractors.Amplify

open Thick

/-- No joint test remains after the addresses are fixed. -/
private theorem unit_test (X Y : Type) [Fintype Y] :
    Test (fun (_ : X) (_ : Y) => 1) 0 := by
  refine ⟨fun _ _ => Or.inl rfl,Unit, inferInstance, fun _ => 1,
    fun _ => Matrix.vecMulVec (fun _ => (1:ℂ)) (fun _ => 1), fun _ => zero_le_one, by simp, ?_, ?_⟩
  · exact fun _ => by rw [pow_zero]; exact Matrix.rank_vecMulVec_le _ _
  · intro x y
    simp [Matrix.vecMulVec]

/-- A fixed positive slope makes the rank cost linear in the accuracy. -/
theorem after_address (T : ℕ) (hT : 1 ≤ T) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ s t h : ℕ, 1 ≤ h →
    ∀ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : X → ℝ) (ν : Y → ℝ)
      (a : X → Word s) (b : Y → Word t),
    Source μ 0 → Source ν 0 → Spread μ a (1/(20*(T:ℝ))) → Spread ν b (1/(20*(T:ℝ))) →
    ∀ B : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2,
    A*h ≤ rank B →
    ∀ M : X → Y → ℝ,
    (∃ (u : X → ℝ) (v : Y → ℝ), Weight u ∧ Weight v ∧
      ∀ x y, 0 < μ x → 0 < ν y → M x y = u x * v y * sign (B (a x) (b y) = 0)) →
    |∑ x, ∑ y, μ x * ν y * M x y| ≤ 1/(2:ℝ)^h := by
  obtain ⟨C, D, hC, _, bound⟩ := soft_large
  have hd : 1 ≤ scale D := by unfold scale; omega
  refine ⟨C*T^2*(scale D)^2, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro s t h hh X Y _ _ μ ν a b hμ hν ha hb B hr M hM
  have hr' : C*h*T^2*(scale (D*(0+1)^2))^2*(0+1)^2 ≤ rank B := by
    simp only [zero_add, one_pow, mul_one]
    exact le_trans (le_of_eq (by ring)) hr
  have z := bound s t 0 h T hT hh X Y _ _ μ ν a b hμ hν ha hb B hr' M hM
    (fun _ _ => 1) (unit_test X Y) (fun _ => 1) (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp)
  simpa only [mul_one] using z

end PolylogExtractors.Amplify

end

/-! ## Large conditional biases must satisfy the graph comparison -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

/-- The constant in the large rank comparison for fixed slope. -/
@[expose] def load (T : ℕ) (hT : 1 ≤ T) := (after_address T hT).choose

variable {U W V X Y : Type} [Fintype X] [Fintype Y]
  [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
  {p : X → ℝ} {q : Y → ℝ} {L T μ : ℕ}
  {a : X → U} {b : Y → W} {f f' : X → V} {g g' : Y → V}
  {M : X → Y → ℝ} {s : Finset X} {t : Finset Y}

theorem Chamber.test (J : V ≃ₗ[𝔽] Dual 𝔽 V) (G B : V →ₗ[𝔽] V)
    (A : Chamber p a f f' L T s) (D : Chamber q b g g' L T t)
    (hp : Source (cond p s) 0) (hq : Source (cond q t) 0)
    (hμ : 1 ≤ μ) (hT : 1 ≤ T) (fit : load T hT * μ ≤ L)
    (inv : Function.Bijective G)
    (sep : ∃ u v, Weight u ∧ Weight v ∧
       ∀ x y, a x = A.addr → b y = D.addr →
         M x y = u x * v y * sign (crossValue J G B (f x) (f' x) (g y) (g' y) = 0))
    (heavy : 1/(2:ℝ)^μ < |∑ x, ∑ y, cond p s x * cond q t y * M x y|) :
    rk (B.comp (extension D.g D.b) - (bridge J A.g A.b).toLinearMap.comp G) ≤ 18*L := by
  apply small_rank J G B A D inv
  by_contra! high
  obtain ⟨u,v,hu,hv,h⟩ := sep
  have bound := (after_address T hT).choose_spec.2 D.j A.j μ hμ Y X _ _
    (cond q t) (cond p s) D.z A.z hq hp D.spread A.spread (form J G B A D)
    (fit.trans high.le) (fun y x => M x y) (separated J G B A D hu hv h)
  apply heavy.not_ge
  refine le_of_eq_of_le (congrArg abs ?_) bound
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm (cond p s x)]

/-- Label each part by one choice of the witness supplied by peeling. -/
@[expose] def witness (S : Selection p (1/(2:ℝ)^L)
    (fun s => Nonempty (Chamber p a f f' L T s))) (i : S.parts) :
    Chamber p a f f' L T i.val :=
  Classical.choice (S.kept i i.property).2

end PolylogExtractors.Amplify

end

/-! ## Finite field tags indexed by site and address -/

section

namespace PolylogExtractors.Amplify

variable {ι K : Type} [Field K] {e : ℕ}

/-- Evaluation by coefficients in increasing degree. -/
@[expose] def tagEval (p : Fin 64 → K) (x : K) : K :=
  ∑ i : Fin 64, p i * x ^ i.val

/-- Replace zero by one to allow division at every address. -/
@[expose] def tagValue (w : ι → Word e → K) (p : Fin 64 → K) (i : ι) (s : Word e) : K := by
  classical
  exact if tagEval p (w i s) = 0 then 1 else tagEval p (w i s)

/-- Ratio between two values of the same tag. -/
@[expose] def ratio (c : ι → Word e → K) (i : ι) (d s : Word e) : K :=
  c i s / c i (s + d)

/-- Bound address fibres and overlap under scalar multiples of Frobenius.
Reversing the direction of a ratio just shifts its address. -/
@[expose] def Separated (f : ℕ) (c : ι → Word e → K) : Prop := by
  classical
  exact (∀ i s, c i s ≠ 0) ∧
    (∀ i d, d ≠ 0 → ∀ z : K,
      (Finset.univ.filter fun s => ratio c i d s = z).card ≤ 30) ∧
    ∀ i j, i ≠ j → ∀ d, d ≠ 0 → ∀ d' v, v ≠ 0 → ∀ a : Fin f,
      (Finset.univ.filter fun s =>
        ∃ y, ratio c i d s = v * (ratio c j d' y) ^ (2 ^ a.val : ℕ)).card ≤ 2 ^ (17 * e / 20)

end PolylogExtractors.Amplify

end

/-! ## Scalar ratios from four edges -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {ι κ K : Type} [Field K] {e f : ℕ} {c : κ → Word e → K}

/-- The diagonal entries for one group of sites on an edge. -/
@[expose] def edgeScalars (c : κ → Word e → K) (j : ι → κ) (h : ι → K)
    (a b : ι → Word e) (i : ι) : K :=
  h i * c (j i) (a i + b i)

/-- The fixed factor from the two edges at the reference right address. -/
@[expose] def cornerFactor (c : κ → Word e → K) (j : ι → κ)
    (a a₀ b₀ : ι → Word e) (i : ι) : K :=
  c (j i) (a₀ i + b₀ i) / c (j i) (a i + b₀ i)

theorem cornerFactor_ne_zero (sep : Separated f c) (j : ι → κ)
    (a a₀ b₀ : ι → Word e) (i : ι) : cornerFactor c j a a₀ b₀ i ≠ 0 :=
  div_ne_zero (sep.1 _ _) (sep.1 _ _)

/-- The scalar at a site as its right address varies. -/
@[expose] def cornerScalar (c : κ → Word e → K) (j : ι → κ)
    (a a₀ b₀ : ι → Word e) (i : ι) (t : Word e) : K :=
  cornerFactor c j a a₀ b₀ i * ratio c (j i) (a i + a₀ i) (a i + t)

/-- The fixed multipliers cancel. Adding the offset changes the first
left address into the second, since the address space is binary. -/
theorem four_corner_scalars (c : κ → Word e → K) (j : ι → κ)
    {h : ι → K} (hh : ∀ i, h i ≠ 0) (a a₀ b b₀ : ι → Word e) :
    edgeScalars c j h a b / edgeScalars c j h a₀ b * edgeScalars c j h a₀ b₀ /
      edgeScalars c j h a b₀ = fun i => cornerScalar c j a a₀ b₀ i (b i) := by
  funext i
  have shift : a i + b i + (a i + a₀ i) = a₀ i + b i := by
    rw [add_add_add_comm, ZModModule.add_self, zero_add, add_comm]
  simp only [Pi.div_apply, Pi.mul_apply, edgeScalars, cornerScalar, cornerFactor, ratio, shift]
  rw [mul_div_assoc, mul_div_mul_left _ _ (hh i), mul_div_mul_left _ _ (hh i), mul_comm]

/-- Address translation is injective, and scaling moves the target of
the ratio fiber from `z` to `z / l`. -/
theorem scaled_ratio_fiber_le (sep : Separated f c) (j : κ) {d : Word e}
    (hd : d ≠ 0) {l : K} (hl : l ≠ 0) (s : Word e) (z : K) :
    (univ.filter fun t => l * ratio c j d (s + t) = z).card ≤ 30 := by
  refine le_trans ?_ (sep.2.1 j d hd (z / l))
  refine card_le_card_of_injOn (s + ·) ?_ (fun _ _ _ _ h => add_left_cancel h)
  intro t ht
  refine mem_filter.mpr ⟨mem_univ _, (eq_div_iff hl).mpr ?_⟩
  exact (mul_comm _ _).trans (mem_filter.mp ht).2

end PolylogExtractors.Amplify

end
