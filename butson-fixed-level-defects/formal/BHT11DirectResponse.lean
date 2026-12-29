module

public import BHT11DirectCoordinates

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Sectors
open BHT11Levels (Axis)
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ}

/-- Frequency b need not be invertible. -/
@[expose] def tick (u : (ZMod q)ˣ) (b : ZMod q) := b * (↑(u⁻¹) : ZMod q)

theorem tick_back (u : (ZMod q)ˣ) (b : ZMod q) : (u : ZMod q) * tick u b = b := by
  have e : (u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := by simp
  calc
    _ = ((u : ZMod q) * (↑(u⁻¹) : ZMod q)) * b := by unfold tick; ring
    _ = _ := by rw [e,one_mul]

/-- Multiply the clock frequency by the reduction of the inverse twisting unit. -/
@[expose] def pulse (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ) (d : Word p r) : Word p r :=
  fun t => ρ (↑(u⁻¹) : ZMod q) * d t

/-- Difference of the two row indicators at the exceptional column block. -/
@[expose] def bumpDiff (s t k : ZMod q) := spike s k - spike t k

/-- Base phase from the outer linear term and the change of the exceptional entry. -/
@[expose] def lead (ζ : ℂ) (u : (ZMod q)ˣ) (s t w k : ZMod q) : ℂ :=
  phase ζ ((u : ZMod q) * (w*k + bumpDiff s t k))

private theorem reduceNat (ρ : ZMod q →+* ZMod p) (n : ℕ) :
    ρ (n : ZMod q) = (n : ZMod p) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,map_zero]
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ,map_add,map_one,ih]

theorem ordinate (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q))
    (s b w z k y : ZMod q) (h d x : Word p r) :
    weight ζ η n s z (s+tick u b) (z-w) h (h-pulse ρ u d) k y x =
      lead ζ u s (s+tick u b) w k * (χ.slice r).pair (-b,d) (y,x) := by
  have he : base u s z (s+tick u b) (z-w) k y =
      (u : ZMod q) * (w*k + bumpDiff s (s+tick u b) k) + -b*y := by
    calc
      _ = (u : ZMod q) * (w*k + bumpDiff s (s+tick u b) k) +
          -((u : ZMod q) * tick u b)*y := by unfold base digit bumpDiff; ring
      _ = _ := by rw [tick_back]
  have hv : (n : ZMod p) * ρ (↑(u⁻¹) : ZMod q) = 1 := by
    rw [← reduceNat ρ n,hn,← map_mul]
    simp
  have hp : (n : ZMod p) * dot h x - (n : ZMod p) * dot (h-pulse ρ u d) x =
      dot d x := by
    change (n : ZMod p) * dot h x - (n : ZMod p) * dot (second ρ u h d) x = _
    rw [dot_swap (second ρ u h d) x,dot_second,dot_swap x h,dot_swap x d]
    calc
      _ = ((n : ZMod p) * ρ (↑(u⁻¹) : ZMod q)) * dot d x := by ring
      _ = _ := by rw [hv,one_mul]
  rw [read_weight χ.base η u n hn,χ.clock.power,χ.clock.power,← χ.clock.minus,
    hp,he,χ.base.plus,mul_assoc]; rfl

/-- Attach a fixed outer residue to an inner residue and word. -/
@[expose] def atRow (s : ZMod q) (U : Slice q p r) : Axis q p r := ((s,U.1),U.2)

/-- One column's contribution to the row equation of the entrywise power. -/
@[expose] def summand (ζ η : ℂ) (n : ℕ) (X : Surface q p r) (i t j : Axis q p r) : ℂ :=
  H q p r ζ η i j ^ n * conj (H q p r ζ η t j ^ n) * (X i j - X t j)

variable [NeZero q] [NeZero p]

/-- Sum the weighted velocity differences for a prescribed pair of rows. -/
@[expose] def response (ζ η : ℂ) (n : ℕ) (X : Surface q p r) (i t : Axis q p r) : ℂ :=
  ∑ j, summand ζ η n X i t j

/-- Read the row equation at the displacements determined by the selected frequencies. -/
@[expose] def probe (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (n : ℕ) (X : Surface q p r) (s b w : ZMod q) (d : Word p r)
    (U : Slice q p r) : ℂ :=
  response ζ η n X (atRow s U) (atRow (s+tick u b) (U-(w,pulse ρ u d)))

/-- Fourier transform in the column variables alone at signed frequency `(-b,d)`. -/
@[expose] def stripe (χ : Characters q p ζ η) (X : Surface q p r) (s k b : ZMod q)
    (d : Word p r) (U : Slice q p r) : ℂ :=
  (χ.slice r).read (panel X s k U) (-b,d)

/-- Group a column label with its Fourier slice to recover the original product index. -/
private def columns (q p r : ℕ) : (ZMod q × Slice q p r) ≃ Axis q p r :=
  ⟨fun a => ((a.1,a.2.1),a.2.2),fun j => (j.1.1,j.1.2,j.2),fun _ => rfl,fun _ => rfl⟩

theorem probe_eq (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q)) (X : Surface q p r)
    (s b w : ZMod q) (d : Word p r) (U : Slice q p r) :
    probe ζ η ρ u n X s b w d U =
      ∑ k, lead ζ u s (s+tick u b) w k *
        (stripe χ X s k b d U - stripe χ X (s+tick u b) k b d (U-(w,pulse ρ u d))) := by
  unfold probe response
  rw [← Equiv.sum_comp (columns q p r),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold stripe Pairing.read
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  change weight ζ η n s U.1 (s+tick u b) (U.1-w) U.2 (U.2-pulse ρ u d) k V.1 V.2 *
    (panel X s k U V - panel X (s+tick u b) k (U-(w,pulse ρ u d)) V) = _
  rw [ordinate χ ρ u n hn]
  ring

end BHT11Direct.Sectors
