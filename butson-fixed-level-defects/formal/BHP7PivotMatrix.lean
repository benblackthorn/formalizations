module

public import BHP7PivotIndex
public import BHP7Octic

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData
open Butson.EightGap.Spin

/-- Zero-based row-major address of a sparse matrix entry. -/
@[expose] def address (w : ℕ) (a : Entry) : ℕ := w * a.i + a.j

/-- Bounds on both indices and vanishing of higher coefficients when integers are required. -/
@[expose] def fits (h w : ℕ) (integral : Bool) (a : Entry) : Prop :=
  a.i < h ∧ a.j < w ∧ (integral = true → a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0)

/-- Decide the bounds and optional integer constraint on one entry. -/
instance fitsDecidable (h w : ℕ) (integral : Bool) (a : Entry) :
    Decidable (fits h w integral a) := by unfold fits; infer_instance

/-- One pass. The threshold after a record is its address plus one. -/
@[expose] def scan (h w : ℕ) (integral : Bool) : ℕ → List Entry → Bool
  | _, [] => true
  | lo, a :: xs =>
    decide (lo ≤ address w a ∧ fits h w integral a) &&
      scan h w integral (address w a + 1) xs

/-- Sparse entries fit the given dimensions and have strictly increasing addresses. -/
@[expose] def Checked (a : Array Entry) (h w : ℕ) (integral : Bool) : Prop :=
  scan h w integral 0 a.toList = true

/-- Decide validity of a sparse array by scanning its ordered entries. -/
instance checkedDecidable (a : Array Entry) (h w : ℕ) (z : Bool) :
    Decidable (Checked a h w z) := by unfold Checked; infer_instance

variable {h w lo : ℕ} {z : Bool} {a b : Entry} {xs : List Entry}

/-- Exact local indices, independent of the row and column permutation ordinals. -/
@[expose] def lookup (i j : ℕ) : List Entry → Option Entry
  | [] => none
  | a :: xs => if a.i = i ∧ a.j = j then some a else lookup i j xs

/-- Collect the four coefficients of an entry in the eighth-root power basis. -/
@[expose] def digits (a : Entry) : Octic := ⟨a.c0, a.c1, a.c2, a.c3⟩

variable {A : Array Entry}

/-- Default zero is exposed only behind a successful sparse check. -/
@[expose] def block (data : {B : Array Entry // Checked B h w z}) :
    Matrix (Fin h) (Fin w) Octic :=
  Matrix.of fun i j =>
    match lookup i.val j.val data.val.toList with
    | none => Octic.integer 0
    | some a => digits a

/-- Integer matrix obtained from the constant terms of validated integral entries. -/
@[expose] def integralBlock (ok : Checked A h w true) : Matrix (Fin h) (Fin w) ℤ :=
  Matrix.of fun i j => (block (h := h) (w := w) (z := true) ⟨A,ok⟩ i j).n0

/-- Both sparse numerator arrays have the required shapes for a single system. -/
@[expose] def SingleData (D : Data) (r d : ℕ) : Prop :=
  Checked D.inverseNumerator r r false ∧ Checked D.schurNumerator r d false

/-- Both numerator arrays have the required shapes and integral entries for a joint system. -/
@[expose] def JointData (D : Data) (r d : ℕ) : Prop :=
  Checked D.inverseNumerator r r true ∧ Checked D.schurNumerator r d true

variable {D : Data} {r d : ℕ}

/-- Inverse numerator of the selected single-system block in eighth-root coordinates. -/
@[expose] def singleN (v : SingleData D r d) : Matrix (Fin r) (Fin r) Octic :=
  block (z := false) ⟨D.inverseNumerator,v.1⟩
/-- Free-column coefficient numerators for the single system. -/
@[expose] def singleT (v : SingleData D r d) : Matrix (Fin r) (Fin d) Octic :=
  block (z := false) ⟨D.schurNumerator,v.2⟩
/-- Integral inverse numerator of the selected joint-system block. -/
@[expose] def jointN (v : JointData D r d) : Matrix (Fin r) (Fin r) ℤ := integralBlock v.1
/-- Integral free-column coefficient numerators for the joint system. -/
@[expose] def jointT (v : JointData D r d) : Matrix (Fin r) (Fin d) ℤ := integralBlock v.2

end Butson.EightGap.PivotIndex
