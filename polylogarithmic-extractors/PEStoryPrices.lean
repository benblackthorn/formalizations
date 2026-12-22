module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import PEThickReach
public import PEVaryRowUnion

public section
noncomputable section

/-! # Rank and coordinates of binary bilinear forms -/

section

namespace PolylogExtractors.Thick

variable {s t n : ℕ} (B C : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2)

/-- Coordinates in the image of the form and evaluation on its basis give two
surjections onto the same cube. -/
theorem bilinear_factor :
    ∃ (f : Word s →ₗ[ZMod 2] Word (rank B)) (g : Word t →ₗ[ZMod 2] Word (rank B)),
      Function.Surjective f ∧ Function.Surjective g ∧
        ∀ x y, B x y = Flat.linear (f x) (g y) := by
  let : Module.Free (ZMod 2) B.range := Module.Free.of_divisionRing (ZMod 2) B.range
  let e : B.range ≃ₗ[ZMod 2] Word (rank B) := (Module.finBasis (ZMod 2) B.range).equivFun
  let f := e.toLinearMap.comp B.rangeRestrict
  let E := B.range.subtype.comp e.symm.toLinearMap
  have hE : Function.Injective E := B.range.injective_subtype.comp e.symm.injective
  let g : Word t →ₗ[ZMod 2] Word (rank B) := LinearMap.pi fun i => E (Pi.single i 1)
  refine ⟨f, g, e.surjective.comp B.surjective_rangeRestrict, ?_, ?_⟩
  · intro w
    obtain ⟨y, hy⟩ := LinearMap.flip_surjective_iff₁.mpr hE (Flat.linear w)
    refine ⟨y, ?_⟩
    change Flat.coords (E.flip y) = w
    rw [hy, Flat.coords_linear]
  · intro x y
    have hg : Flat.linear (g y) = E.flip y := Flat.linear_coords (E.flip y)
    calc
      B x y = E (f x) y := by simp [E, f]
      _ = Flat.linear (g y) (f x) := by rw [hg]; rfl
      _ = Flat.linear (f x) (g y) := by
        change (∑ i, f x i * g y i) = ∑ i, g y i * f x i
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PolylogExtractors.Thick

end

/-! ## Comparisons on a fixed pair of slope pieces -/

section

open Classical

namespace PolylogExtractors.Thick

variable {X Y : Type} {n c s t : ℕ}

/-- A character of the quadratic tuple factors on the support of a piece. -/
@[expose] def Chart (μ : X → ℝ) (ν : Y → ℝ) (a : X → Word s) (b : Y → Word t)
    (U : X → Y → Word n)
    (B : Word n →ₗ[ZMod 2] Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2) :=
  ∀ ξ, ∃ (u : X → ℝ) (v : Y → ℝ), Weight u ∧ Weight v ∧
    ∀ x y, 0 < μ x → 0 < ν y →
      phase ξ (U x y) = u x * v y * sign (B ξ (a x) (b y) = 0)

variable [Fintype X] [Fintype Y]

/-- Every nonconstant component of the first label has small correlation. -/
@[expose] def Fresh (μ : X → ℝ) (ν : Y → ℝ) (U : X → Y → Word n) (A : X → Y → ℝ)
    (E : Word n →ₗ[ZMod 2] Word c) (ε : ℝ) :=
  ∀ ξ : Word c, ξ ≠ 0 → ∀ (u : X → ℝ) (v : Y → ℝ), Weight u → Weight v →
    |∑ x, ∑ y, μ x * ν y * u x * v y * A x y * phase (Flat.transpose E ξ) (U x y)| ≤ ε

end PolylogExtractors.Thick

end

/-! ## Coordinates of a frequency-dependent row label -/

section

namespace PolylogExtractors.Vary

local notation "𝔽" => ZMod 2
variable {X : Type} {n s m : ℕ}

/-- Binary trilinear forms on words of lengths n, s and m. -/
abbrev Forms (n s m : ℕ) :=
  Word n →ₗ[𝔽] Word s →ₗ[𝔽] Word m →ₗ[𝔽] 𝔽

/-- At a fixed row this is linear in the frequency, even if the source
label is a completely arbitrary function of the input. -/
@[expose] def row (a : X → Word s) (B : Forms n s m) : Rows X n m :=
  fun x => {
    toFun := fun ξ => Flat.coords (B ξ (a x))
    map_add' := by intro ξ η; rw [map_add]; rfl
    map_smul' := by intro c ξ; rw [map_smul]; rfl }

/-- The polar pairing becomes an ordinary Walsh sign. -/
theorem walsh (a : X → Word s) (B : Forms n s m) (x : X) (ξ : Word n) (y : Word m) :
    sign (B ξ (a x) y = 0) = phase (row a B x ξ) y := by
  rw [Fourier.swap]
  change _ = sign (Flat.linear (Flat.coords (B ξ (a x))) y = 0)
  rw [Flat.linear_coords]

end PolylogExtractors.Vary

end

/-! ## One-sided Jensen inequality for a signed correlation -/

section

namespace PolylogExtractors.Lift

open Finset

private theorem phase_sum {p r : ℕ} (u : Word r) (v : Fin p → Word r) (s : Finset (Fin p)) :
    phase u (∑ i ∈ s, v i) = ∏ i ∈ s, phase u (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase, sign]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, Fourier.sum_input, ih]

/-- Apply Jensen to the signed row means, then expand each row on independent columns. -/
theorem power {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
    {p r : ℕ} {a : X → Word r} {b : Y → Word r} {M : X → Y → ℝ}
    (he : Even p) (hμ : Source μ 0) :
    |∑ x, ∑ y, μ x * ν y * M x y * phase (a x) (b y)| ^ p ≤
      ∑ x, μ x * ∑ y : Fin p → Y, (∏ i, ν (y i)) *
        (phase (a x) (∑ i, b (y i)) * (∏ i, M x (y i))) := by
  -- The row expansion holds for arbitrary column weights, even at exponent zero.
  let row (x : X) := ∑ y, ν y * (M x y * phase (a x) (b y))
  have corr : (∑ x, ∑ y, μ x * ν y * M x y * phase (a x) (b y)) =
      ∑ x, μ x * row x := by
    simp only [row, mul_sum, mul_assoc]
  rw [corr, he.pow_abs]
  calc
    _ ≤ ∑ x, μ x * row x ^ p := by
      have hc : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ p) := he.convexOn_pow
      simpa only [smul_eq_mul] using
        hc.map_sum_le (p := row) (fun x _ => hμ.1 x) hμ.2.1 (fun _ _ => Set.mem_univ _)
    _ = _ := by
      refine sum_congr rfl fun x _ => congrArg (μ x * ·) ?_
      unfold row
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib, prod_mul_distrib, phase_sum, mul_comm (∏ i, M x (y i))]

/-- A product of bounded entries in a single row remains bounded. -/
theorem prod_weight {X Y : Type} {M : X → Y → ℝ} (h : ∀ x y, |M x y| ≤ 1)
    {p : ℕ} (x : X) (y : Fin p → Y) : |∏ i, M x (y i)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => h x (y i))

end PolylogExtractors.Lift

end

/-! ## Products of columns at a common row -/

section

open Classical Finset

namespace PolylogExtractors.Lift

/-- Independent copies of a source have total mass one, even for the empty tuple. -/
theorem copies {Y : Type} [Fintype Y] (p : ℕ) {ν : Y → ℝ} (hν : Source ν 0) :
    Source (fun y : Fin p → Y => ∏ i, ν (y i)) 0 := by
  refine ⟨fun y => prod_nonneg fun i _ => hν.1 (y i), ?_, ?_⟩
  · rw [← Fintype.prod_sum (fun _ : Fin p => ν)]
    simp [hν.2.1]
  · intro y
    rw [pow_zero, div_one]
    exact prod_le_one₀ (fun i _ => hν.1 (y i)) fun i _ => by
      simpa only [pow_zero, div_one] using hν.2.2 (y i)

end PolylogExtractors.Lift

end

/-! ## Powering a table after deleting labels of small total weight -/

section

open Finset

namespace PolylogExtractors.Lift.Two

variable {X Y : Type} [Fintype X] [Fintype Y] {m p : ℕ} {D s : ℝ}
  {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m} {F : X → Y → ℝ}

/-- An absolute correlation, with the two original labels retained. -/
@[expose] def score (μ : X → ℝ) (ν : Y → ℝ) (a : X → Word m) (b : Y → Word m)
    (F : X → Y → ℝ) : ℝ :=
  |∑ x, ∑ y, μ x * ν y * F x y * phase (a x) (b y)|

/-- Product weight of a tuple of p independent draws from μ. -/
@[expose] def many (p : ℕ) (μ : X → ℝ) (x : Fin p → X) := ∏ i, μ (x i)
/-- Binary sum of the labels of all p draws. -/
@[expose] def label (p : ℕ) (a : X → Word m) (x : Fin p → X) := ∑ i, a (x i)
/-- Restrict F to rows passing G, setting other entries to zero. -/
@[expose] def kept (G : X → Bool) (F : X → Y → ℝ) (x : X) (y : Y) :=
  if G x then F x y else 0
/-- Product of p column evaluations on rows passing G, zero on other rows. -/
@[expose] def table (p : ℕ) (G : X → Bool) (F : X → Y → ℝ) (x : X) (y : Fin p → Y) :=
  if G x then ∏ i, F x (y i) else 0

theorem law (p : ℕ) (hμ : Source μ 0) : Source (many p μ) 0 := copies p hμ

omit [Fintype X] [Fintype Y] in
theorem bounded {G : X → Bool} (h : ∀ x y, |F x y| ≤ 1) :
    ∀ x y, |table p G F x y| ≤ 1 := by
  intro x y
  unfold table
  split
  · exact prod_weight h x y
  · simp

theorem jensen {G : X → Bool} (hp : 1 ≤ p) (he : Even p)
    (hμ : Source μ 0) :
    score μ ν a b (kept G F) ^ p ≤ score μ (many p ν) a (label p b) (table p G F) := by
  refine (power (ν := ν) (a := a) (b := b) (M := kept G F) he hμ).trans ?_
  apply le_trans _ (le_abs_self _)
  apply le_of_eq
  simp only [mul_sum, label, many, mul_assoc]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  have hh : (∏ i, kept G F x (y i)) = table p G F x y := by
    unfold table kept
    cases hx : G x
    · simp [show p ≠ 0 by omega]
    · simp
  rw [hh, mul_comm (phase _ _)]

end PolylogExtractors.Lift.Two

end

/-! ## The mass of a transcript -/

section

open Classical
namespace PolylogExtractors.History

variable {Ω T X Y U : Type}

variable [Fintype Ω]

/-- Probability of a transcript. -/
@[expose] def mass (w : Ω → ℝ) (H : Ω → T) (t : T) :=
  marginalLaw w H t

end PolylogExtractors.History

end

/-! ## Sums and tests of marginal laws -/

section

open Classical Finset

namespace PolylogExtractors.History

variable {Ω T X U V : Type} {q k : ℕ}

variable [Fintype Ω] {w : Ω → ℝ} {H : Ω → T} {A : Ω → X}

theorem source_zero (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Source w 0 := by
  refine ⟨hw, hs, fun i => ?_⟩
  simpa only [pow_zero, div_one, hs] using
    (single_le_sum (f := w) (fun j _ => hw j) (mem_univ i))

theorem mass_nn (hw : ∀ i, 0 ≤ w i) (H : Ω → T) (t : T) : 0 ≤ mass w H t :=
  Net.marg_pos hw H t

theorem mass_sum [Fintype T] (w : Ω → ℝ) (H : Ω → T) :
    ∑ t, mass w H t = ∑ i, w i := Net.marg_sum w H

theorem mass_test [Fintype T] (w : Ω → ℝ) (H : Ω → T) (f : T → ℝ) :
    ∑ t, mass w H t * f t = ∑ i, w i * f (H i) :=
  (Compression.moved w H f).symm

end PolylogExtractors.History

end

/-! ## The entropy bound at zero for a marginal law -/

section

open Classical Finset

namespace PolylogExtractors.History
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {k s n : ℕ}

theorem mass_source (hp : Source p s) (f : X → Y) : Source (mass p f) 0 :=
  source_zero (mass_nn hp.1 f) ((mass_sum _ _).trans hp.2.1)

end PolylogExtractors.History

end

/-! ## Source sizes and accumulated error -/

section

namespace PolylogExtractors.History.Schedule
open Readout Tower

theorem scaled_fee {a c e : ℕ} (h : a+e ≤ c) :
    (2:ℝ)^a * (1 / 2^c) ≤ 1 / 2^e := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

end PolylogExtractors.History.Schedule

end
