module

public import Cyc22DigitsLabelCentralFlatTwoSets
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {s t y z : F}

open Classical in
private theorem pair_cases (f : ℕ × ℕ → ℤ) (hst : s ≠ t) (hyz : y ≠ z) :
    (if same y z t s then f (pairBin y z s) else 0) =
      (if s ∈ diagonalSites y z ∧ t ∈ diagonalSites y z then f (2,1) else 0) +
      (if s ∈ largeFibre y z ∧ t ∈ largeFibre y z then f (1,0) else 0) +
      (if s ∈ smallFibre y z ∧ t ∈ smallFibre y z then f (0,0) else 0) := by
  classical
  have hl : Disjoint (diagonalSites y z) (largeFibre y z) := skew_separate _ _ _
  have hs : Disjoint (diagonalSites y z) (smallFibre y z) := skew_separate _ _ _
  have ht := skew_disjoint hyz
  let D := fun i => i ∈ diagonalSites y z
  let L := fun i => i ∈ largeFibre y z
  let S := fun i => i ∈ smallFibre y z
  by_cases h : same y z t s
  · rw [ite_eq_left h]
    rcases (class_iff hyz hst).mp h with hd|hL|hS
    · rw [diagonal_bin hyz hd.1,ite_eq_left hd,
        ite_eq_right (fun e : L s ∧ L t => Finset.disjoint_left.mp hl hd.1 e.1),
        ite_eq_right (fun e : S s ∧ S t => Finset.disjoint_left.mp hs hd.1 e.1),add_zero,add_zero]
    · rw [large_bin hyz hL.1,
        ite_eq_right (fun e : D s ∧ D t => Finset.disjoint_left.mp hl e.1 hL.1),
        ite_eq_left hL,
        ite_eq_right (fun e : S s ∧ S t => Finset.disjoint_left.mp ht hL.1 e.1),zero_add,add_zero]
    · rw [small_bin hyz hS.1,
        ite_eq_right (fun e : D s ∧ D t => Finset.disjoint_left.mp hs e.1 hS.1),
        ite_eq_right (fun e : L s ∧ L t => Finset.disjoint_left.mp ht e.1 hS.1),
        ite_eq_left hS,zero_add,zero_add]
  · have hn := mt (class_iff hyz hst).mpr h
    rw [ite_eq_right h,ite_eq_right (fun e => hn (.inl e)),
      ite_eq_right (fun e => hn (.inr (.inl e))),
      ite_eq_right (fun e => hn (.inr (.inr e))),zero_add,zero_add]

theorem class_price (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b : Bool)
    (p : ColumnCode) (hyz : y ≠ z) (T : Keys) (ht : T ∈ keyPairs) :
    slotPrice q f w (pairedRow b T {y,z},physicalColumn p) =
      (if T ∈ pairsOf (diagonalSites y z) then f (2,1) else 0) +
      (if T ∈ pairsOf (largeFibre y z) then f (1,0) else 0) +
      (if T ∈ pairsOf (smallFibre y z) then f (0,0) else 0) := by
  classical
  obtain ⟨s,t,hst,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp ht)
  simp only [at_pair q f w b p hst hyz,in_pair hst,pair_cases f hst hyz]

/-- One unordered minority two-set and one actual signed column
mask. Each unordered omission is taken once, including overlaps. -/
theorem omission_sum (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b : Bool)
    (p : ColumnCode) (Y : Keys) (hy : Y ∈ keyPairs) :
    (∑ T ∈ keyPairs, slotPrice q f w (pairedRow b T Y,physicalColumn p)) =
      f (0,0) + 3*f (1,0) + 6*f (2,1) := by
  obtain ⟨y,z,hyz,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp hy)
  rw [Finset.sum_congr rfl (class_price q f w b p hyz),
    Finset.sum_add_distrib,Finset.sum_add_distrib,pair_sum,pair_sum,pair_sum,
    diagonal_size hyz,large_size hyz,small_size hyz,
    show Nat.choose 4 2 = 6 by decide,show Nat.choose 3 2 = 3 by decide,
    show Nat.choose 2 2 = 1 by decide]
  simp only [Nat.cast_ofNat,Nat.cast_one]
  ring

/-- Parity, physical column parameters and two sets for zero-hole masks. -/
abbrev ZeroInput := Bool × ColumnCode × Keys × Keys

/-- Order: majority row parity, physical column code,
unordered actual minority keys, unordered omitted majority keys. -/
def zeroBook : Finset ZeroInput :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (keyPairs ×ˢ keyPairs))

theorem book_mem {b : Bool} {p : ColumnCode} {Y T : Keys} :
    (b,p,Y,T) ∈ zeroBook ↔ Y.card = 2 ∧ T.card = 2 := by
  simp only [zeroBook,Finset.mem_product,Finset.mem_univ,true_and,pairs_mem]

theorem zeroBook_sum (f : ZeroInput → ℤ) :
    (∑ a ∈ zeroBook, f a) =
      ∑ b : Bool, ∑ p : ColumnCode, ∑ Y ∈ keyPairs, ∑ T ∈ keyPairs, f (b,p,Y,T) := by
  simp only [zeroBook,Finset.sum_product]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
