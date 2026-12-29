module

public import BHP8JointGlue

public section

/- Multiplication on the finite piece is checked after M projection,
   not by asserting U^4 = 1 on the whole 36-dimensional space. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Joint

open Butson.EightMoment.Rotation (Input Mat U)

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}
    (d : Input K L M R W J R₂ W₂ J₂) (a : SplitFrame K) (b : SplitFrame L)

include d in
private theorem commute_M (n : ℕ) : M * U^n = U^n * M := by
  induction n with
  | zero => rw [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, d.mu, ← Matrix.mul_assoc]

include d in
theorem marked_reduce (n : ℕ) : U^(n%4) * M = U^n * M := by
  have skip (m : ℕ) : (U^4)^m * M = M := by
    induction m with
    | zero => rw [pow_zero, Matrix.one_mul]
    | succ m ih => rw [pow_succ, Matrix.mul_assoc, d.fourth, ih]
  calc
    _ = U^(n%4) * ((U^4)^(n/4) * M) := by rw [skip]
    _ = _ := by rw [← Matrix.mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem compose_block (f : SplitFrame K)
    {P Q : Mat Cell} {X Y : Mat TripleIndex}
    (p : P * f.embed = f.embed * X) (q : Q * f.embed = f.embed * Y) :
    (P * Q) * f.embed = f.embed * (X * Y) := by
  calc
    _ = P * (Q * f.embed) := Matrix.mul_assoc _ _ _
    _ = P * (f.embed * Y) := by rw [q]
    _ = (P * f.embed) * Y := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [p, Matrix.mul_assoc]

include d in
private theorem compose_mark {P Q : Mat Cell} {i j : Fin 4}
    (p : P * M = U^i.val * M) (q : Q * M = U^j.val * M) :
    (P * Q) * M = U^(i+j).val * M := by
  calc
    _ = P * (Q * M) := Matrix.mul_assoc _ _ _
    _ = P * (M * U^j.val) := by rw [q, commute_M d]
    _ = (P * M) * U^j.val := (Matrix.mul_assoc _ _ _).symm
    _ = U^i.val * (U^j.val * M) := by rw [p, Matrix.mul_assoc, commute_M d]
    _ = _ := by rw [← Matrix.mul_assoc, ← pow_add, Fin.val_add, marked_reduce d]

include d in
theorem glue_one : glue a b M 1 1 0 = 1 := by
  simp only [glue, Matrix.mul_one, a.project, b.project, Fin.val_zero,
    pow_zero, Matrix.one_mul, d.part.cover]

include d in
theorem glue_mul (X Y X' Y' : Mat TripleIndex) (i j : Fin 4) :
    glue a b M (X*X') (Y*Y') (i+j) =
      glue a b M X Y i * glue a b M X' Y' j :=
  on_blocks d a b
    ((glue_first d a b _ _ _).trans
      (compose_block a (glue_first d a b X Y i) (glue_first d a b X' Y' j)).symm)
    ((glue_second d a b _ _ _).trans
      (compose_block b (glue_second d a b X Y i) (glue_second d a b X' Y' j)).symm)
    ((glue_last d a b _ _ _).trans
      (compose_mark d (i := i) (j := j) (glue_last d a b X Y i) (glue_last d a b X' Y' j)).symm)

end Butson.EightMoment.PeakBridge.Joint
end
