module

public import Order25SchurRankCertificate
public import Order25ProfileLexRoster
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod

/-! Identify the ranks associated with the stabilizer of 00001 and check the first pivot. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Order25.RowIncidence.Schur (Stage rank_of_checked rank_cut)

/-- A change of row and fibre labels together with its ordered list of elimination pivots. -/
structure Ticket00001 where
  /-- Values of the row permutation on the five field elements in order. -/
  rowMap : Fin 5 → F
  /-- The coefficient multiplying the fibre coordinate in the substitution. -/
  scale : F
  /-- The translation added after scaling the fibre coordinate. -/
  shift : F
  /-- Each entry gives the pivot row, pivot column and inverse in elimination order. -/
  pivots : List (Fin 25 × Fin 45 × F)

/-- Pivot lists for the stabilizer of profile 00001 in the order used by its certificates. -/
@[expose] def tickets00001 : Fin 16 → Ticket00001 := ![
  ⟨![0,1,2,3,4],1,0,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(15,7,4),(16,16,1),(20,8,4),(21,17,1),(23,19,1)]⟩,
  ⟨![0,1,2,3,4],2,1,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,25,2),(13,26,2),(14,27,2),(15,7,4),(16,16,1),(17,20,2),
      (18,21,2),(19,22,2),(20,8,4),(21,17,1),(23,19,1)]⟩,
  ⟨![0,1,2,3,4],3,2,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,3),(13,21,3),(14,22,3),(15,7,4),(16,16,1),(17,25,4),
      (18,26,4),(19,27,4),(20,8,4),(21,17,1),(23,19,1)]⟩,
  ⟨![0,1,2,3,4],4,3,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,21,4),(14,22,4),(15,7,4),(16,16,1),(20,8,4),
      (21,17,1),(23,19,1)]⟩,
  ⟨![2,1,0,4,3],1,0,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(13,20,2),(15,7,4),(16,16,1),(18,25,2),(20,8,4),(21,17,1),
      (23,19,1)]⟩,
  ⟨![2,1,0,4,3],2,1,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,25,2),(13,20,2),(14,26,4),(15,7,4),(16,16,1),(17,21,4),
      (18,22,3),(20,8,4),(21,17,1),(23,19,1)]⟩,
  ⟨![2,1,0,4,3],3,2,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,3),(13,22,2),(14,21,1),(15,7,4),(16,16,1),(17,25,4),
      (18,26,1),(20,8,4),(21,17,1),(23,19,1)]⟩,
  ⟨![2,1,0,4,3],4,3,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,21,4),(14,22,4),(15,7,4),(16,16,1),(20,8,4),
      (21,17,1),(23,19,1)]⟩,
  ⟨![3,1,4,2,0],1,0,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,22,2),(15,7,4),(16,16,1),(17,25,4),(18,27,2),
      (20,8,4),(21,17,1),(22,30,4),(23,19,1)]⟩,
  ⟨![3,1,4,2,0],2,1,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,22,2),(14,25,2),(15,7,4),(16,16,1),(17,21,4),
      (20,8,4),(21,17,1),(22,26,4),(23,19,1)]⟩,
  ⟨![3,1,4,2,0],3,2,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,21,3),(14,25,1),(15,7,4),(16,16,1),(17,26,3),
      (18,22,1),(20,8,4),(21,17,1),(22,27,3),(23,19,1)]⟩,
  ⟨![3,1,4,2,0],4,3,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,21,4),(14,22,4),(15,7,4),(16,16,1),(18,25,2),
      (20,8,4),(21,17,1),(22,27,1),(23,19,1)]⟩,
  ⟨![4,1,3,0,2],1,0,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,22,1),(15,7,4),(16,16,1),(17,25,4),(18,27,1),
      (20,8,4),(21,17,1),(22,30,4),(23,19,1)]⟩,
  ⟨![4,1,3,0,2],2,1,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,22,1),(14,25,2),(15,7,4),(16,16,1),(17,21,4),
      (18,26,1),(20,8,4),(21,17,1),(22,27,3),(23,19,1)]⟩,
  ⟨![4,1,3,0,2],3,2,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,22,4),(14,21,4),(15,7,4),(16,16,1),(17,25,3),
      (20,8,4),(21,17,1),(22,26,4),(23,19,1)]⟩,
  ⟨![4,1,3,0,2],4,3,[(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),(8,12,4),
      (9,13,4),(10,6,4),(11,15,1),(12,20,4),(13,21,4),(14,22,4),(15,7,4),(16,16,1),(18,25,2),
      (20,8,4),(21,17,1),(22,27,1),(23,19,1)]⟩]

/-- Matrix on the original labels 5k+s and successive f,g,j,h,P−I groups. -/
@[expose] def rawGauge00001 (t : Ticket00001) : Matrix (Fin 25) (Fin 45) F :=
  Matrix.of fun i j =>
    let k : F := (i.val/5 : ℕ)
    let s : F := (i.val%5 : ℕ)
    let sk := t.rowMap ⟨s.val,ZMod.val_lt s⟩
    let kk := t.scale*k+t.shift
    let p := 5*kk.val+sk.val
    let c := j.val
    if c < 5 then (if c=s.val then 1 else 0)
    else if c < 10 then (if c-5=k.val then 1 else 0)
    else if c < 15 then (if c-10=s.val then k else 0)
    else if c < 20 then (if c-15=k.val then printedProfile 1 k s else 0)
    else (if c-20=p then 1 else 0) - (if c-20=i.val then 1 else 0)

/-- Retain the pivot position and its inverse and discard the residual matrix. -/
@[expose] def readPivot (p : Stage F (Fin 25) (Fin 45)) : Fin 25 × Fin 45 × F :=
  (p.1,p.2.1,p.2.2.1)

/-- Attach no asserted rank to an input. Both exact pivot list and every
untrusted flat table must agree before obtaining this certificate's rank. -/
theorem ticket_rank00001 (i : Fin 16) (ps : List (Stage F (Fin 25) (Fin 45)))
    (addressed : ps.map readPivot = (tickets00001 i).pivots)
    (valid : _root_.Order25.RowIncidence.Schur.Checked (rawGauge00001 (tickets00001 i)) ps) :
    (rawGauge00001 (tickets00001 i)).rank = (tickets00001 i).pivots.length := by
  have h := congrArg List.length addressed
  rw [List.length_map] at h
  exact (rank_of_checked _ _ valid).trans h

/-- The first pivot for the identity substitution on profile 00001. -/
theorem first_pivot00001 :
    (rawGauge00001 (tickets00001 0)).rank =
      1+(_root_.Order25.RowIncidence.Schur.cut (rawGauge00001 (tickets00001 0)) 0 0 1).rank := by
  apply rank_cut
  decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
