module

public import Cyc22LengthTerms
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators

/- Padded right kernel of F[A,V] on the actual 22 labelled sites.
   No choice of a pivot or of an order on either shore. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary

/-- Vanishing of a signal outside the given column set. -/
@[expose] def On (V : Finset G) (f : G → ℂ) : Prop := ∀ i, i ∉ V → f i = 0
/-- Signal supported on the columns with zero Fourier values on the rows. -/
@[expose] def Fault (q : ℂ) (A V : Finset G) (f : G → ℂ) : Prop :=
  On V f ∧ ∀ i ∈ A, wave q f i = 0

/-- Kernel of the linear map defined by the restricted Fourier matrix. -/
abbrev Null (q : ℂ) (A V : Finset G) :=
  LinearMap.ker (subFourier q A V).mulVecLin

/-- Restriction of a signal to the subtype of selected columns. -/
@[expose] def clip (V : Finset G) (f : G → ℂ) : ↥V → ℂ := fun i => f i.val
/-- Extension of a selected-column signal by zero to the full group. -/
@[expose] def pad (V : Finset G) (w : ↥V → ℂ) (i : G) : ℂ := if h : i ∈ V then w ⟨i,h⟩ else 0

variable {q : ℂ} {A V : Finset G} {f g : G → ℂ}

theorem pad_on (V : Finset G) (w : ↥V → ℂ) : On V (pad V w) := by
  intro i hi
  rw [pad, dite_eq_right hi]

theorem clip_pad (V : Finset G) (w : ↥V → ℂ) : clip V (pad V w) = w := by
  funext i
  rw [clip, pad, dite_eq_left i.property]

theorem clip_ne (h : On V f) (n : f ≠ 0) : clip V f ≠ 0 := by
  intro e
  apply n
  funext i
  by_cases hi : i ∈ V
  · exact congrFun e ⟨i,hi⟩
  exact h i hi

theorem action (q : ℂ) (A : Finset G) (h : On V f) (i : ↥A) :
    (subFourier q A V).mulVecLin (clip V f) i = wave q f i.val := by
  change (∑ j : ↥V, coeff q i.val j.val * f j.val) =
    ∑ j : G, coeff q i.val j * f j
  calc
    _ = ∑ j ∈ V, coeff q i.val j * f j :=
      (Finset.sum_subtype V (p := fun j => j ∈ V) (fun _ => Iff.rfl)
        (fun j => coeff q i.val j * f j)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ V) (fun j _ hj => by rw [h j hj, mul_zero])

theorem in_kernel (q : ℂ) (A : Finset G) (h : On V f) :
    clip V f ∈ Null q A V ↔ Fault q A V f := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    refine ⟨h, ?_⟩
    intro i hi
    exact (action q A h ⟨i,hi⟩).symm.trans (congrFun e ⟨i,hi⟩)
  · intro hf
    funext i
    exact (action q A h i).trans (hf.2 i.val i.property)

theorem dimension (q : ℂ) (A V : Finset G) :
    (subFourier q A V).rank + Module.finrank ℂ (Null q A V) = V.card := by
  have h := LinearMap.finrank_range_add_finrank_ker (subFourier q A V).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  exact h

theorem deficient (q : ℂ) (A V : Finset G) :
    (subFourier q A V).rank < V.card ↔ ∃ f, f ≠ 0 ∧ Fault q A V f := by
  have h := dimension q A V
  have k : 0 < Module.finrank ℂ (Null q A V) ↔ ∃ w : Null q A V, w ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero
  constructor
  · intro hr
    have pos : 0 < Module.finrank ℂ (Null q A V) := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,Nat.add_zero] at h
      exact (ne_of_lt hr) h
    obtain ⟨w,hw⟩ := k.mp pos
    refine ⟨pad V w.val, ?_, (in_kernel q A (pad_on V w.val)).mp ?_⟩
    · intro e
      apply hw
      apply Subtype.ext
      rw [← clip_pad V w.val, e]; rfl
    · rw [clip_pad]
      exact w.property
  · rintro ⟨f,hf,hk⟩
    let w : Null q A V := ⟨clip V f, (in_kernel q A hk.1).mpr hk⟩
    have hw : w ≠ 0 := fun he => clip_ne hk.1 hf (congrArg Subtype.val he)
    have hp := k.mpr ⟨w,hw⟩
    rw [← h]
    exact Nat.lt_add_of_pos_right hp

theorem proportional (hr : (subFourier q A V).rank + 1 = V.card)
    (hf : Fault q A V f) (nf : f ≠ 0) (hg : Fault q A V g) (ng : g ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, c * f i = g i := by
  let u : Null q A V := ⟨clip V f, (in_kernel q A hf.1).mpr hf⟩
  let v : Null q A V := ⟨clip V g, (in_kernel q A hg.1).mpr hg⟩
  have nu : u ≠ 0 := fun h => clip_ne hf.1 nf (congrArg Subtype.val h)
  have hd := dimension q A V
  have hone : Module.finrank ℂ (Null q A V) = 1 := Nat.add_left_cancel (hd.trans hr.symm)
  obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) u nu).mp hone v
  have eh (i : G) : c * f i = g i := by
    by_cases hi : i ∈ V
    · exact congrFun (congrArg (fun w : Null q A V => w.val) he) ⟨i,hi⟩
    rw [hf.1 i hi, hg.1 i hi, mul_zero]
  refine ⟨c, ?_, eh⟩
  intro h
  apply ng
  funext i
  exact (eh i).symm.trans (by rw [h, zero_mul]; rfl)

theorem swap_rank (q : ℂ) (A V : Finset G) :
    (subFourier q V A).rank = (subFourier q A V).rank := by
  have h : subFourier q V A = (subFourier q A V).transpose := by
    apply Matrix.ext
    intro i j
    change q ^ (i.val.val * j.val.val) = q ^ (j.val.val * i.val.val)
    rw [Nat.mul_comm]
  rw [h, Matrix.rank_transpose]

end Cyc22.LengthInterface.Boundary
end
