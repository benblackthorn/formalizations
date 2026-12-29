module

public import BHAmplificationTensors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import BHT11DirectShadow

public section

/-! A rational basis of the rational tangents has a dual basis inside
the same space. Their dot products are unchanged on passing to real entries. -/

noncomputable section
namespace BHT11Amplify
open Module BHMain.Exceptional

variable {I J : Type} [Fintype I] [Fintype J]

/-- Rational phase solutions. -/
abbrev RatTangent (K : Matrix I I ℂ) := Tangent (Rat.castHom ℂ) K

/-- Real phase solutions. -/
abbrev RealTangent (K : Matrix I I ℂ) := Tangent Complex.ofRealHom K

/-- The finite index of the chosen basis of rational tangents. -/
abbrev Slot (K : Matrix I I ℂ) := Fin (finrank ℚ (RatTangent K))

/-- Basis of rational solutions before scalar extension. -/
abbrev rationalBasis (K : Matrix I I ℂ) : Basis (Slot K) ℚ (RatTangent K) :=
  finBasis ℚ (RatTangent K)

/-- Number of rational basis vectors in terms of the printed dimension. -/
theorem slot_count (K : Matrix I I ℂ) : Fintype.card (Slot K) = rational K := by
  rw [rational, full_space, Fintype.card_fin]

variable {K : Matrix I I ℂ} {H : Matrix J J ℂ}

private theorem definite (X : RatTangent K) (h : pair X X = 0) : X = 0 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => mul_self_nonneg (X.val a b)))).mp h i
      (Finset.mem_univ _)
  exact (Finset.sum_mul_self_eq_zero_iff _ (X.val i)).mp row j (Finset.mem_univ _)

private theorem pair_comm (X Y : RatTangent K) : pair X Y = pair Y X :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm (X.val a b) (Y.val a b)

private theorem dual_exists (K : Matrix I I ℂ) (i : Slot K) :
    ∃ X : RatTangent K, ∀ j : Slot K, pair X (rationalBasis K j) = if i = j then 1 else 0 := by
  let read : RatTangent K →ₗ[ℚ] (Slot K → ℚ) :=
    LinearMap.pi fun j => pair (rationalBasis K j)
  have inj : Function.Injective read := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hx
    have e : pair X = 0 := by
      apply (rationalBasis K).ext
      intro j
      exact (pair_comm _ _).trans (congrFun hx j)
    exact definite X (congrArg (fun f : RatTangent K →ₗ[ℚ] ℚ => f X) e)
  have dim : finrank ℚ (RatTangent K) = finrank ℚ (Slot K → ℚ) := by
    rw [finrank_pi, Fintype.card_fin]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨X, eq⟩ := surj (fun j => if i = j then 1 else 0)
  exact ⟨X, fun j => (pair_comm _ _).trans (congrFun eq j)⟩

/-- A dual vector with respect to the unweighted entry pairing. -/
def dual (K : Matrix I I ℂ) (i : Slot K) : RatTangent K :=
  Classical.choose (dual_exists K i)

/-- Biorthogonality over the rationals. -/
theorem dual_basis (K : Matrix I I ℂ) (i j : Slot K) :
    pair (dual K i) (rationalBasis K j) = if i = j then 1 else 0 :=
  Classical.choose_spec (dual_exists K i) j

/-- Extend the entries of a rational tangent to real numbers. -/
@[expose] def realize (X : RatTangent K) : RealTangent K :=
  ⟨Matrix.of fun i j => Rat.castHom ℝ (X.val i j), by
    intro i t ne
    simpa only [Matrix.of_apply, BHT11Direct.Small.compatible] using X.property i t ne⟩

/-- Biorthogonality persists after scalar extension. -/
theorem realized_dual (K : Matrix I I ℂ) (i j : Slot K) :
    pair (realize (dual K i)) (realize (rationalBasis K j)) = if i = j then 1 else 0 := by
  have e := congrArg (Rat.castHom ℝ) (dual_basis K i j)
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    apply_ite (Rat.castHom ℝ), map_zero, map_one] at e
  exact e

/-- Rational contractions extend entry by entry. -/
theorem realize_contract [Nonempty I] (hK : hadamard K) (X : RatTangent K)
    (Z : RatTangent (product K H)) :
    contract hK (realize X) (realize Z) = realize (contract hK X Z) := by
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, Rat.castHom ℝ (X.val i j) * Rat.castHom ℝ (Z.val (i,a) (j,b))) =
    Rat.castHom ℝ (∑ i, ∑ j, X.val i j * Z.val (i,a) (j,b))
  rw [map_sum]
  simp only [map_sum, map_mul]

end BHT11Amplify
