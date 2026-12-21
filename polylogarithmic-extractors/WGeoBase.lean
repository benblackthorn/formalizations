module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the changes to the shared proofs. -/

public import OAITensorLayout
public import WalshRank

import OAITensorPriceBasic

/-! # Binary phases, signals and wires -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

theorem bits_word (n : ℕ) : bits (Word n) = n := by
  change bits (Fin n → ZMod 2) = n
  rw [bits_fun, Nat.card_fin, bits_eq, ZMod.card]
  norm_num [Real.logb_self_eq_one]

/-- Two signal wires and the two ends of a bundle of four auxiliary wires. -/
abbrev Tile (A : Type) := Gate A × Pair (Gate A)

/-- A symmetric nondegenerate sign pairing on a finite group of exponent dividing two. -/
structure Walsh (A : Type) [AddCommGroup A] [Fintype A] where
  /-- The complex-valued sign pairing on two group elements. -/
  chi : PhaseMat A
  add_self : ∀ x : A, x + x = 0
  symm : ∀ x y, chi x y = chi y x
  add : ∀ x y z, chi (x+y) z = chi x z * chi y z
  unit : ∀ x y, ‖chi x y‖ = 1
  star_eq : ∀ x y, star (chi x y) = chi x y
  sq : ∀ x y, chi x y * chi x y = 1
  delta : ∀ x, ∑ y, chi x y = if x = 0 then (Fintype.card A : ℂ) else 0

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem Walsh.chi_zero_left (b : Walsh A) (y : A) : b.chi 0 y = 1 := by
  simpa only [zero_add, b.sq] using b.add 0 0 y

theorem Walsh.chi_add_right (b : Walsh A) (x y z : A) :
    b.chi x (y + z) = b.chi x y * b.chi x z := by
  rw [b.symm x (y + z), b.add, b.symm y x, b.symm z x]

theorem Walsh.add_eq_zero_iff (b : Walsh A) (x y : A) : x + y = 0 ↔ x = y :=
  ⟨fun h => add_right_cancel (h.trans (b.add_self y).symm),
    fun h => h ▸ b.add_self x⟩

theorem Walsh.sum_chi_overlap (b : Walsh A) (x y : A) :
    (∑ s : A, b.chi x s * b.chi y s) = if x = y then (Fintype.card A : ℂ) else 0 := by
  simp_rw [← b.add, b.delta, b.add_eq_zero_iff]

/-- Fourier coefficient of the matrix after multiplication by the Walsh signs. -/
@[expose]
def coeff (b : Walsh A) (M : PhaseMat A) (s t : A) : ℂ :=
  (∑ i, ∑ j, M i j * b.chi i j * b.chi s i * b.chi t j) / (Fintype.card A : ℂ)^2

/-- Crossing array with a coefficient at the two offsets and characters indexed by σ. -/
@[expose]
def cross (b : Walsh A) (f : PhaseMat A) (σ : Pair A) (z : Gate A) : ℂ :=
  let dx := z.1.1 + z.1.2
  let dy := z.2.1 + z.2.2
  b.chi z.1.2 z.2.2 * f dx dy * b.chi dx σ.1 * b.chi dy σ.2

/-- Locations of the two pairs of signal endpoints. -/
@[expose]
def lines (u u' v v' : Plane) (A : Type) : Layout Plane (Gate A) :=
  (Layout.wire u u' A).prod (Layout.wire v v' A)

/-- Two signal wires and a third wire carrying a pair of labels. -/
@[expose]
def stage (u u' v v' t t' : Plane) (A : Type) : Layout Plane (Stage A) :=
  (lines u u' v v' A).prod (Layout.wire t t' (Pair A))

/-- Two signal lines through the origin and the auxiliary bundle on the third line. -/
@[expose]
def tile (p q d : Plane) (A : Type) : Layout Plane (Tile A) :=
  (lines p (-p) q (-q) A).prod (Layout.wire d (-d) (Gate A))

/-- Tensor product of a crossing with the equality test for four auxiliary labels. -/
@[expose]
def crossed (b : Walsh A) (f : PhaseMat A) (σ : Pair A) : Tile A → ℂ :=
  tmul (cross b f σ) (wire (Gate A) ℂ)

/-- Total length of two signal wires and four auxiliary wires between opposite sites. -/
@[expose]
def wt (p q d : Plane) : ℝ := 2 * ‖p‖ + 2 * ‖q‖ + 8 * ‖d‖

/-- Site half a unit below the centre of the lower edge. -/
@[expose]
def mid : Plane := xy 0 (-(1/2))
/-- The point at height R on the ray of direction (−s, 1) for positive R. -/
@[expose]
def leftRay (s R : ℝ) : Plane := xy (-s*R) R
/-- Point at height 2R on the vertical axis. -/
@[expose]
def auxRay (R : ℝ) : Plane := xy 0 (2*R)

theorem xy_zero : xy 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem dist_xy (a b c d : ℝ) :
    dist (xy a b) (xy c d) = Real.sqrt ((a-c)^2 + (b-d)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [xy, Real.dist_eq, sq_abs]

theorem dist_top_bot (s : ℝ) : dist (top s) (bot s) = 1 := by
  norm_num [top, bot, dist_xy]

/-- Layout with signal endpoints at the corners and two wires on the centre line. -/
@[expose]
def rectangle (s : ℝ) (A : Type) : Layout Plane (Stage A) :=
  stage (top s) (bot s) (top (-s)) (bot (-s)) cent 0 A

end WalshRank.Bridge
