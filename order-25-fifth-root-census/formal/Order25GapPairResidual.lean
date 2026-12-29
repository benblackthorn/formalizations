module

public import Order25GapPairAction
public import Order25LinesPhysical
import Order25GapPairPhysical
import Order25LinesEntries

public section

/- Two actual coefficient transforms for each fixed physical row.
   Only the given scalar embedding is used to lift a tangent vector. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate
open LegendrePairs.Order25.Lines (Gram tone_unit)

/-- The row transform with weights Hᵢⱼ times the conjugate of Hₗⱼ. -/
def coeff (H : Square) (i : Axis) (v : Axis → ℂ) (l : Axis) : ℂ :=
  ∑ j, H i j * conj (H l j) * v j

/-- The conjugate transpose of the row transform scaled by 1/25. -/
def restore (H : Square) (i : Axis) (w : Axis → ℂ) (j : Axis) : ℂ :=
  ∑ l, H l j * conj (H i j) * w l / 25

theorem restore_coeff (H : Square) (gram : Gram (turn H))
    (flat : ∀ i j, H i j * conj (H i j) = 1) (i : Axis) (v : Axis → ℂ) :
    restore H i (coeff H i v) = v := by
  funext j
  have dir (m : Axis) : (∑ l, H l j * conj (H l m)) = if j=m then 25 else 0 :=
    gram j m
  calc
    _ = ∑ m, (∑ l, H l j * conj (H l m)) * (H i m * conj (H i j) * v m / 25) := by
      unfold restore coeff
      simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_eq_single j]
      · rw [dir,ite_eq_left rfl,flat,one_mul]
        ring
      · intro m _ ne
        rw [dir,ite_eq_right (Ne.symm ne),zero_mul]
      · simp

theorem coeff_restore (H : Square) (gram : Gram H)
    (flat : ∀ i j, H i j * conj (H i j) = 1) (i : Axis) (w : Axis → ℂ) :
    coeff H i (restore H i w) = w := by
  funext l
  calc
    _ = ∑ m, (∑ j, H m j * conj (H l j)) * (w m / 25) := by
      unfold coeff restore
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = (H i j * conj (H i j)) * (H m j * conj (H l j) * (w m / 25)) := by ring
        _ = _ := by rw [flat,one_mul]
    _ = _ := by
      rw [Finset.sum_eq_single l]
      · rw [gram l l,ite_eq_left rfl]
        ring
      · intro m _ ne
        rw [gram m l,ite_eq_right ne,zero_mul]
      · simp

theorem act_row (H : Square) (X : V) (i : Axis) :
    actOn H X i = restore H i (fun l => coeff H i (X l) l) := by
  funext j
  change (∑ l, ∑ m, rectangle H i j l m * X l m) =
    ∑ l, H l j * conj (H i j) * coeff H i (X l) l / 25
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold coeff
  rw [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold rectangle
  rw [map_mul]
  ring

variable {K : Type} [Field K]

/-- Apply the scalar homomorphism to every velocity to get a complex matrix. -/
@[expose]
def extend (σ : K →+* ℂ) (X : Matrix Axis Axis K) : V :=
  Matrix.of fun i j => σ (X i j)

theorem eqs_iff_rows (σ : K →+* ℂ) (X : Matrix Axis Axis K) (H : Square) :
    X ∈ eqs σ H ↔
      ∀ i, coeff H i (extend σ X i) = fun l => coeff H i (extend σ X l) l := by
  have residual (i l : Axis) :
      (∑ j, H i j * conj (H l j) * (σ (X i j) - σ (X l j))) =
        coeff H i (extend σ X i) l - coeff H i (extend σ X l) l := by
    unfold coeff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_sub _ _ _
  constructor
  · intro h i
    funext l
    by_cases e : i=l
    · subst l; rfl
    · exact sub_eq_zero.mp ((residual i l).symm.trans (h i l e))
  · intro h i l _
    exact (residual i l).trans (sub_eq_zero.mpr (congrFun (h i) l))

theorem eqs_iff_fixed (b : Bool) (u : F) (hu : u ≠ 0)
    (σ : K →+* ℂ) (X : Matrix Axis Axis K) :
    X ∈ eqs σ (board b u) ↔ actOn (board b u) (extend σ X) = extend σ X := by
  obtain ⟨gr,gc⟩ := both_grams b u hu
  have flat (i j : Axis) : board b u i j * conj (board b u i j) = 1 :=
    tone_unit (u * digit b i j)
  rw [eqs_iff_rows]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    exact congrFun ((act_row (board b u) (extend σ X) i).trans
      ((congrArg (restore (board b u) i) (h i).symm).trans
        (restore_coeff _ gc flat i _))) j
  · intro h i
    have e := congrArg (fun Z : V => Z i) h
    change actOn (board b u) (extend σ X) i = extend σ X i at e
    rw [act_row] at e
    exact (congrArg (coeff (board b u) i) e.symm).trans (coeff_restore _ gr flat i _)

theorem eqs_iff_modes (b : Bool) (u : F) (hu : u ≠ 0)
    (σ : K →+* ℂ) (X : Matrix Axis Axis K) :
    X ∈ eqs σ (board b u) ↔
      packed b u (pack (extend σ X)) = pack (extend σ X) := by
  rw [eqs_iff_fixed b u hu,← packed_read b u hu]
  constructor
  · exact congrArg pack
  · intro e
    have h := congrArg unpack e
    rw [unpack_pack,unpack_pack] at h
    exact h

end LegendrePairs.Order25.FifthCensus.GapPair
end
