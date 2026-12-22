module

public import Mathlib.Data.Fintype.Pigeonhole
public import PEArcProofPairing

public section
noncomputable section

/-! # A large graph intersection from a small residual label rank -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Module Six Tower
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L] [Fintype L]

/-- One transpose works for every pair of slopes, even if Y has a kernel.
The available dimensions are counted by the annihilator of the image
of the rival kernel under the distinguished label. -/
theorem row_intersections (Y : L × L →ₗ[𝔽] L × L) :
    ∃ T : (L × L) →+ (L × L), ∀ (x y : L) (r : ℕ),
      left (row (mult x)) ((row (mult y)).comp Y) ≤ r →
      2 ^ (finrank 𝔽 L - r) ≤ graphIntersection T x y := by
  classical
  obtain ⟨J, hJ⟩ := product_pairing L
  refine ⟨transposePair J Y, fun x y r hr => ?_⟩
  let S := (ker ((row (mult y)).comp Y)).map (row (mult x))
  have mem (p : S.dualAnnihilator) : ∃ b,
      transposePair J Y (b, y * b) = (J.symm p.val, x * J.symm p.val) := by
    have inRange : p.val.comp (row (mult x)) ∈ range ((row (mult y)).comp Y).dualMap := by
      rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro v hv
      exact (S.mem_dualAnnihilator p.val).mp p.property _ ⟨v, hv, rfl⟩
    obtain ⟨q, hq⟩ := inRange
    change q.comp ((row (mult y)).comp Y) = p.val.comp (row (mult x)) at hq
    refine ⟨J.symm q, ?_⟩
    change pairRead J ((pairRow J (J.symm q, y * J.symm q)).comp Y) = _
    rw [pairRow_graph J hJ, J.apply_symm_apply, LinearMap.comp_assoc, hq, pairRead_graph J hJ]
  have hc : Nat.card S.dualAnnihilator ≤ graphIntersection (transposePair J Y) x y := by
    apply Nat.card_le_card_of_injective (fun p => ⟨J.symm p.val, mem p⟩)
    intro a b h
    exact Subtype.ext (J.symm.injective (congrArg Subtype.val h))
  refine le_trans ?_ hc
  rw [Module.natCard_eq_pow_finrank (K := 𝔽), Nat.card_eq_fintype_card, ZMod.card]
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  change finrank 𝔽 S ≤ r at hr
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {V : Type} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]

/-- Restrict both readings to a section of the two distinguished coordinates.
The resulting map is independent of both slopes. -/
theorem projected_intersections (U V₀ U' V' : V →ₗ[𝔽] L)
    (onto : Function.Surjective (U.prod V₀)) :
    ∃ T : (L × L) →+ (L × L), ∀ (x y : L) (r : ℕ),
      left (U + (mult x).comp V₀) (U' + (mult y).comp V') ≤ r →
      2 ^ (finrank 𝔽 L - r) ≤ graphIntersection T x y := by
  obtain ⟨σ, hσ⟩ := (U.prod V₀).exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  obtain ⟨T, hT⟩ := row_intersections ((U'.prod V').comp σ)
  refine ⟨T, fun x y r h => hT x y r ?_⟩
  change left ((row (mult x)).comp (U.prod V₀)) ((row (mult y)).comp (U'.prod V')) ≤ r at h
  have g := (Six.restrict _ _ σ).trans h
  rwa [LinearMap.comp_assoc, LinearMap.comp_assoc, hσ, LinearMap.comp_id] at g

end PolylogExtractors.Arc.Image

end

/-! ## The scalar correspondence on an arbitrary binary extension -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Six Module
local notation "𝔽" => ZMod 2

variable {F L : Type} [Field F] [Field L] [Algebra 𝔽 L]

/-- A pair (s,t) of scalars should satisfy A(t·u) = s·A(u). -/
abbrev defect (e : F →+* L) (A : L →ₗ[𝔽] L) (s t : F) :=
  A.comp (mult (e t)) - (mult (e s)).comp A

variable [Fintype L] {e : F →+* L} {A : L →ₗ[𝔽] L} {s t u v : F} {h k : ℕ}

theorem defect_unique (p : rk (defect e A s t) ≤ h) (q : rk (defect e A s v) ≤ k)
    (small : h + k < rk A) : t = v := by
  by_contra ne
  have hn := sub_ne_zero.mpr (e.injective.ne ne)
  have onto : Function.Surjective (mult (e t - e v)) :=
    fun a => ⟨(e t - e v)⁻¹ * a, mul_inv_cancel_left₀ hn a⟩
  have eq : A.comp (mult (e t - e v)) = defect e A s t - defect e A s v := by
    rw [defect, defect, sub_sub_sub_cancel_right]
    apply LinearMap.ext
    intro a
    change A ((e t - e v) * a) = A (e t * a) - A (e v * a)
    rw [sub_mul, map_sub]
  apply small.not_ge
  rw [← rk_comp_surj _ onto, eq]
  exact (rk_sub _ _).trans (Nat.add_le_add p q)

theorem defect_add (p : rk (defect e A s t) ≤ h) (q : rk (defect e A u v) ≤ k) :
    rk (defect e A (s + u) (t + v)) ≤ h + k := by
  have add (a b : L) : mult (a + b) = mult a + mult b := LinearMap.ext fun _ => add_mul ..
  rw [defect, map_add, map_add, add, add, comp_add, add_comp, add_sub_add_comm]
  exact (rk_add _ _).trans (Nat.add_le_add p q)

theorem defect_mul (p : rk (defect e A s t) ≤ h) (q : rk (defect e A u v) ≤ k) :
    rk (defect e A (s * u) (t * v)) ≤ h + k := by
  have mul (a b : L) : mult (a * b) = (mult a).comp (mult b) :=
    LinearMap.ext fun _ => mul_assoc ..
  have eq : defect e A (s * u) (t * v) =
      (defect e A s t).comp (mult (e v)) + (mult (e s)).comp (defect e A u v) := by
    simp only [defect, map_mul, mul, sub_comp, comp_sub, LinearMap.comp_assoc, sub_add_sub_cancel]
  rw [eq]
  exact (rk_add _ _).trans
    (Nat.add_le_add ((rk_comp_left _ _).trans p) ((rk_comp_right _ _).trans q))

/-- A total relation with a large enough A is induced by one field map. -/
theorem defect_hom (large : 3 * h < rk A) (total : ∀ s, ∃ t, rk (defect e A s t) ≤ h) :
    ∃ φ : F →+* F, ∀ s t, rk (defect e A s t) ≤ h → t = φ s := by
  choose f hf using total
  have unique (s t : F) (ht : rk (defect e A s t) ≤ h + h) : f s = t :=
    defect_unique (hf s) ht (by omega)
  let φ : F →+* F :=
    { toFun := f
      map_zero' := unique 0 0 (by
        rw [defect, map_zero, mult, mulLeft_zero_eq_zero, comp_zero, zero_comp,
          sub_self, rk, range_zero, finrank_bot]
        exact Nat.zero_le _)
      map_one' := unique 1 1 (by
        rw [defect, map_one, mult, mulLeft_one, comp_id, id_comp, sub_self, rk,
          range_zero, finrank_bot]
        exact Nat.zero_le _)
      map_add' := fun a b => unique _ _ (defect_add (hf a) (hf b))
      map_mul' := fun a b => unique _ _ (defect_mul (hf a) (hf b)) }
  exact ⟨φ, fun s t ht => defect_unique ht (hf s) (by omega)⟩

end PolylogExtractors.Arc.Image

end

/-! ## Approximate intertwining determines a field automorphism -/

section

namespace PolylogExtractors.Arc
open Tower Six LinearMap
local notation "𝔽" => ZMod 2

variable {i j h k : ℕ}

variable {e : K i →+* K j} {A : K j →ₗ[𝔽] K j} {s t u v : K i}

theorem transport_power (σ : K i ≃ₐ[𝔽] K i) :
    ∃ m : ℕ, ∀ s, σ s = s ^ (2 ^ m : ℕ) := by
  obtain ⟨m, hm⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow 𝔽 (K i)).surjective σ
  refine ⟨m.val, fun s => ?_⟩
  rw [← hm, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

end PolylogExtractors.Arc

end

/-! ## From ratios of differences to an affine Frobenius relation -/

section

namespace PolylogExtractors.Arc
open Tower Six
local notation "𝔽" => ZMod 2

variable {i j h : ℕ} {U : Type} [Fintype U] {x y : U → K i}

/-- A collision of ordered pairs represents any scalar as a ratio of differences.
The second indices must differ, so the denominator is nonzero. -/
theorem ratio_surjective (hx : Function.Injective x)
    (size : 2 ^ deg i < (Fintype.card U) ^ 2) (s : K i) :
    ∃ a b c d : U, c ≠ d ∧ s = (x a - x b) / (x c - x d) := by
  have hc : Fintype.card (K i) < Fintype.card (U × U) := by
    rw [Tower.card, Fintype.card_prod, ← sq]
    exact size
  obtain ⟨⟨b, c⟩, ⟨a, d⟩, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : U × U => x p.1 + s * x p.2) hc
  change x b + s * x c = x a + s * x d at eq
  have cd : c ≠ d := by
    intro e
    rw [e] at eq
    exact ne (Prod.ext (hx (add_right_cancel eq)) e)
  refine ⟨a, b, c, d, cd, (eq_div_iff (sub_ne_zero.mpr (hx.ne cd))).mpr ?_⟩
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (s * x c)]
  exact eq

end PolylogExtractors.Arc

end

/-! ## Undoing the change to reciprocal slopes -/

section

namespace PolylogExtractors.Arc
open Tower
local notation "𝔽" => ZMod 2

/-- The pole cannot occur because the reciprocal on the left is nonzero. -/
private theorem reciprocal_shift {F : Type} [Field F] {d t α β : F}
    (hd : d ≠ 0) (ht : t ≠ 0) (hβ : β ≠ 0) (h : d⁻¹ = α * t⁻¹ + β) :
    d = β⁻¹ + -(β⁻¹ * (α / β)) / (t + α / β) := by
  have e : d⁻¹ = β * ((t + α / β) / t) := by
    rw [h, add_div, div_self ht, mul_add, mul_one, ← mul_div_assoc,
      mul_div_cancel₀ _ hβ, div_eq_mul_inv, add_comm]
  have hp : t + α / β ≠ 0 := by
    intro hz
    rw [hz, zero_div, mul_zero] at e
    exact inv_ne_zero hd e
  have q : t / (t + α / β) = 1 - (α / β) / (t + α / β) := by
    rw [one_sub_div hp, add_sub_cancel_right]
  rw [inv_eq_iff_eq_inv.mp e, mul_inv, inv_div, q, mul_sub, mul_one, neg_div,
    ← sub_eq_add_neg, mul_div_assoc]

/-- One affine relation on reciprocal slopes gives one map on the entire
family of original slopes, including every point left after removing the anchor. -/
theorem semilinear_of_reciprocals {i m : ℕ} {U : Type} {x y : U → K i}
    {x₀ y₀ α β : K i} (hα : α ≠ 0) (hx : ∀ u, x u ≠ x₀) (hy : ∀ u, y u ≠ y₀)
    (h : ∀ u, (y u - y₀)⁻¹ = α * (x u - x₀)⁻¹ ^ (2 ^ m : ℕ) + β) :
    (∃ a b : K i, a ≠ 0 ∧ ∀ u, y u = a * x u ^ (2 ^ m : ℕ) + b) ∨
    (∃ a b t : K i, a ≠ 0 ∧ ∀ u, y u = b + a / (x u ^ (2 ^ m : ℕ) - t)) := by
  have : CharP (K i) 2 := charP_of_injective_algebraMap (algebraMap 𝔽 (K i)).injective 2
  have eq (u : U) : (y u - y₀)⁻¹ =
      α * (x u ^ (2 ^ m : ℕ) - x₀ ^ (2 ^ m : ℕ))⁻¹ + β := by
    rw [h u, inv_pow, sub_pow_char_pow]
  by_cases hβ : β = 0
  · refine .inl ⟨α⁻¹, y₀ - α⁻¹ * x₀ ^ (2 ^ m : ℕ), inv_ne_zero hα, fun u => ?_⟩
    have d := inv_eq_iff_eq_inv.mp (eq u)
    rw [hβ, add_zero, mul_inv, inv_inv, mul_sub] at d
    rw [sub_eq_iff_eq_add.mp d, sub_add_eq_add_sub, add_sub_assoc]
  refine .inr ⟨-(β⁻¹ * (α / β)), β⁻¹ + y₀, x₀ ^ (2 ^ m : ℕ) - α / β,
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hβ) (div_ne_zero hα hβ)), fun u => ?_⟩
  have ht : x u ^ (2 ^ m : ℕ) - x₀ ^ (2 ^ m : ℕ) ≠ 0 := by
    rw [← sub_pow_char_pow]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hx u))
  have d := reciprocal_shift (sub_ne_zero.mpr (hy u)) ht hβ (eq u)
  rw [sub_eq_iff_eq_add.mp d, add_right_comm, sub_sub_eq_add_sub, ← sub_add_eq_add_sub]

end PolylogExtractors.Arc

end

/-! ## An affine relation on the reciprocal coordinates -/

section

namespace PolylogExtractors.Arc.Image

open Tower Six
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L] [Fintype L] {i h : ℕ}
  {e : K i →+* L} {A : L →ₗ[𝔽] L} {U : Type} [Fintype U] {X Y : U → K i}

/-- The field map acts on every ratio. Two fixed indices then give the affine coefficients. -/
theorem affine_relation (large : 3 * h < rk A)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (size : 2 ^ deg i < (Fintype.card U) ^ 2)
    (hr : ∀ a b c d, c ≠ d → rk (defect e A
      ((X a - X b) / (X c - X d)) ((Y a - Y b) / (Y c - Y d))) ≤ h) :
    ∃ (m : ℕ) (α β : K i), α ≠ 0 ∧ ∀ p, Y p = α * X p ^ (2 ^ m : ℕ) + β := by
  have total (s : K i) : ∃ t, rk (defect e A s t) ≤ h := by
    obtain ⟨a, b, c, d, cd, rfl⟩ := ratio_surjective hx size s
    exact ⟨_, hr a b c d cd⟩
  obtain ⟨φ, hφ⟩ := defect_hom large total
  let ψ : K i →ₐ[𝔽] K i :=
    { φ with commutes' := RingHom.congr_fun (RingHom.ext_zmod
        (φ.comp (algebraMap 𝔽 (K i))) (algebraMap 𝔽 (K i))) }
  let σ := AlgEquiv.ofBijective ψ ⟨ψ.injective, Finite.surjective_of_injective ψ.injective⟩
  obtain ⟨m, hm⟩ := transport_power σ
  obtain ⟨_, _, c, d, cd, _⟩ := ratio_surjective hx size 0
  have dx := sub_ne_zero.mpr (φ.injective.ne (hx.ne cd))
  have dy := sub_ne_zero.mpr (hy.ne cd)
  let α := (Y c - Y d) / (φ (X c) - φ (X d))
  refine ⟨m, α, Y d - α * φ (X d), div_ne_zero dy dx, fun a => ?_⟩
  have eq := hφ _ _ (hr a d c d cd)
  rw [map_div₀, map_sub, map_sub, div_eq_iff dy, div_mul_comm] at eq
  change Y a - Y d = α * (φ (X a) - φ (X d)) at eq
  have hf : φ (X a) = X a ^ (2 ^ m : ℕ) := hm (X a)
  rw [← hf, sub_eq_iff_eq_add.mp eq, mul_sub, sub_add_eq_add_sub, add_sub_assoc]

end PolylogExtractors.Arc.Image

end

/-! ## Reciprocal coordinates relative to a fixed graph match -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Six
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L]
  {x x₀ y y₀ : L} {T : (L × L) →+ (L × L)}

/-- Restrict the additive map `T` to the vertical axis. -/
abbrev vertical (T : (L × L) →+ (L × L)) :=
  (T.toZModLinearMap 2).comp (inr 𝔽 L L)

/-- First coordinate of `T (0,u)` as a binary linear function of `u`. -/
abbrev edge (T : (L × L) →+ (L × L)) :=
  (fst 𝔽 L L).comp (vertical T)

/-- Second coordinate of the vertical image minus `x₀` times its first coordinate. -/
abbrev corner (T : (L × L) →+ (L × L)) (x₀ : L) :=
  (snd 𝔽 L L).comp (vertical T) - (mult x₀).comp (edge T)

/-- Taking the difference at the anchor before scaling retains the full first
    coordinate map there. The other two blocks are common to all comparisons. -/
theorem normalize (T : (L × L) →+ (L × L)) (hx : x ≠ x₀) (hy : y ≠ y₀) :
    let X := (x - x₀)⁻¹
    let Y := (y - y₀)⁻¹
    (mult X).comp ((residual T x₀ y₀ - residual T x y).comp (mult Y)) =
      (first T y₀).comp (mult Y) + edge T - (mult X).comp (corner T x₀) := by
  intro X Y
  apply LinearMap.ext
  intro a
  have shift : T (Y * a, y * (Y * a)) = T (Y * a, y₀ * (Y * a)) + T (0, a) := by
    rw [← map_add]
    apply congrArg T
    apply Prod.ext
    · exact (add_zero _).symm
    change y * (Y * a) = y₀ * (Y * a) + a
    rw [← sub_eq_iff_eq_add', ← sub_mul]
    exact mul_inv_cancel_left₀ (sub_ne_zero.mpr hy) a
  have hf : first T y (Y * a) = first T y₀ (Y * a) + edge T a := congrArg Prod.fst shift
  have hs : second T y (Y * a) = second T y₀ (Y * a) + (vertical T a).2 := congrArg Prod.snd shift
  have eq : residual T x₀ y₀ (Y * a) - residual T x y (Y * a) =
      (x - x₀) * (first T y₀ (Y * a) + edge T a) - corner T x₀ a := by
    change (second T y₀ (Y * a) - x₀ * first T y₀ (Y * a)) -
      (second T y (Y * a) - x * first T y (Y * a)) =
      _ - ((vertical T a).2 - x₀ * edge T a)
    rw [hf, hs]
    ring
  change (x - x₀)⁻¹ * (residual T x₀ y₀ (Y * a) - residual T x y (Y * a)) =
    first T y₀ (Y * a) + edge T a - (x - x₀)⁻¹ * corner T x₀ a
  rw [eq, mul_sub, inv_mul_cancel_left₀ (sub_ne_zero.mpr hx)]

theorem normalized_rank [Fintype L] {r : ℕ}
    (h₀ : rk (residual T x₀ y₀) ≤ r) (h : rk (residual T x y) ≤ r)
    (hx : x ≠ x₀) (hy : y ≠ y₀) :
    rk ((first T y₀).comp (mult (y - y₀)⁻¹) + edge T -
      (mult (x - x₀)⁻¹).comp (corner T x₀)) ≤ 2 * r := by
  rw [← normalize T hx hy, two_mul]
  exact (rk_comp_right _ _).trans ((rk_comp_left _ _).trans
    ((rk_sub _ _).trans (Nat.add_le_add h₀ h)))

end PolylogExtractors.Arc.Image

end

/-! ## Eliminating the two common blocks by differences and ratios -/

section

namespace PolylogExtractors.Arc.Image

open LinearMap Six
local notation "𝔽" => ZMod 2

variable {L : Type} [Field L] [Algebra 𝔽 L] [Fintype L]
  {A B D : L →ₗ[𝔽] L} {h k r : ℕ}

theorem difference {x y x' y' : L}
    (p : rk (A.comp (mult y) + B - (mult x).comp D) ≤ h)
    (q : rk (A.comp (mult y') + B - (mult x').comp D) ≤ k) :
    rk (A.comp (mult (y - y')) - (mult (x - x')).comp D) ≤ h + k := by
  have e : A.comp (mult (y - y')) - (mult (x - x')).comp D =
      (A.comp (mult y) + B - (mult x).comp D) -
      (A.comp (mult y') + B - (mult x').comp D) := by
    apply LinearMap.ext
    intro a
    change A ((y - y') * a) - (x - x') * D a =
      (A (y * a) + B a - x * D a) - (A (y' * a) + B a - x' * D a)
    rw [sub_mul, map_sub, sub_mul, sub_sub_sub_comm (A (y * a) + B a),
      add_sub_add_right_eq_sub]
  rw [e]
  exact (rk_sub _ _).trans (Nat.add_le_add p q)

theorem ratio {x y x' y' : L}
    (p : rk (A.comp (mult y) - (mult x).comp D) ≤ h)
    (q : rk (A.comp (mult y') - (mult x').comp D) ≤ k)
    (hx : x' ≠ 0) (hy : y' ≠ 0) :
    rk (A.comp (mult (y / y')) - (mult (x / x')).comp A) ≤ h + k := by
  have onto : Function.Surjective (mult y') := fun a =>
    ⟨y'⁻¹ * a, mul_inv_cancel_left₀ hy a⟩
  have e : (A.comp (mult (y / y')) - (mult (x / x')).comp A).comp (mult y') =
      (A.comp (mult y) - (mult x).comp D) -
      (mult (x / x')).comp (A.comp (mult y') - (mult x').comp D) := by
    apply LinearMap.ext
    intro a
    change A (y / y' * (y' * a)) - x / x' * A (y' * a) =
      (A (y * a) - x * D a) - x / x' * (A (y' * a) - x' * D a)
    rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hy, ← mul_assoc (x / x') x',
      div_mul_cancel₀ _ hx, sub_sub_sub_cancel_right]
  rw [← rk_comp_surj _ onto, e]
  exact (rk_sub _ _).trans (Nat.add_le_add p ((rk_comp_right _ _).trans q))

/-- The same map A approximately intertwines every ratio of differences. -/
theorem differences_ratio {U : Type} {X Y : U → L}
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (p : ∀ a, rk (A.comp (mult (Y a)) + B - (mult (X a)).comp D) ≤ 2 * r)
    (a b c d : U) (hcd : c ≠ d) :
    rk (A.comp (mult ((Y a - Y b) / (Y c - Y d))) -
      (mult ((X a - X b) / (X c - X d))).comp A) ≤ 8 * r := by
  refine (ratio (difference (p a) (p b)) (difference (p c) (p d))
    (sub_ne_zero.mpr (hx.ne hcd)) (sub_ne_zero.mpr (hy.ne hcd))).trans_eq ?_
  omega

end PolylogExtractors.Arc.Image

end
