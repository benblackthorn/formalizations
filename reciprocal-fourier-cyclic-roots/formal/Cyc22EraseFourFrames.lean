module

public import Cyc22EraseSquareFourPayment
public import Cyc22EraseSplitTags
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame

/-- Position index within a parity layer. -/
abbrev K := Split.Key
/-- Two subsets of the common parity-layer index set. -/
abbrev LayerPair := Finset K × Finset K
/-- Translation and nonzero slope indices for affine changes. -/
abbrev MapKey := Fin 11 × Fin 10

/-- Keys remain Fin 11 on the actual grid. Arithmetic takes place in the prime field. -/
@[expose] def fld (x : K) : ZMod 11 := x
/-- Nonzero slope associated with a map key. -/
@[expose] def step (w : MapKey) : ZMod 11 := fld w.2.succ
/-- Affine change of the eleven residues. -/
@[expose] def aff (w : MapKey) (x : K) : K := fld w.1 + step w * fld x

theorem aff_zero (w : MapKey) : aff w 0 = w.1 := by
  change fld w.1 + step w * 0 = fld w.1
  rw [mul_zero, add_zero]

theorem aff_one (w : MapKey) : fld (aff w 1) = fld w.1 + step w := by
  change fld w.1 + step w * 1 = _
  rw [mul_one]

theorem affine_inj (w : MapKey) : Function.Injective (aff w) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hn : step w ≠ 0 := by
    have h : ∀ a : Fin 10, fld a.succ ≠ 0 := by decide
    exact h w.2
  intro x y h
  change fld w.1 + step w * fld x = fld w.1 + step w * fld y at h
  have e : fld x = fld y := mul_left_cancel₀ hn (add_left_cancel h)
  exact e

/-- Joint affine image of two parity layers. -/
@[expose] def move (w : MapKey) (p : LayerPair) : LayerPair :=
  (p.1.image (aff w), p.2.image (aff w))

theorem move_cards (w : MapKey) (p : LayerPair) :
    (move w p).1.card = p.1.card ∧ (move w p).2.card = p.2.card ∧
    ((move w p).2 \ (move w p).1).card = (p.2 \ p.1).card := by
  simp only [move]
  rw [← Finset.image_sdiff _ _ (affine_inj w)]
  exact ⟨Finset.card_image_of_injective _ (affine_inj w),
    Finset.card_image_of_injective _ (affine_inj w),
    Finset.card_image_of_injective _ (affine_inj w)⟩

/-- Sum of the field coordinates of a layer subset. -/
@[expose] def moment (T : Finset K) : ZMod 11 := ∑ x ∈ T, fld x

/-- p.1 is missing on the long layer; p.2 is present on the short layer. -/
@[expose] def put (b : Bool) (p : LayerPair) : Finset G :=
  Finset.univ.filter (fun i : G =>
    (Split.peel i).2 ∈ (if (Split.peel i).1 = b then p.1ᶜ else p.2))

theorem read_bit (b k : Bool) (p : LayerPair) :
    Split.layer (put b p) k = (if k = b then p.1ᶜ else p.2) := by
  ext i
  rw [Split.in_layer]
  simp [put, Split.peel_tag]

theorem put_sizes (b : Bool) (p : LayerPair) :
    (put b p).card = (11 - p.1.card) + p.2.card ∧
    minoritySize (put b p) = min (11 - p.1.card) p.2.card ∧
    doubled (put b p) = (p.2 \ p.1).card := by
  have h : p.1ᶜ ∩ p.2 = p.2 \ p.1 := by ext; simp [and_comm]
  have k : p.2 ∩ p.1ᶜ = p.2 \ p.1 := by ext; simp
  unfold minoritySize doubled
  rw [Split.split_card]
  cases b <;> simp [read_bit, h, k, Finset.card_compl, K, Split.Key,
    Fintype.card_fin, Nat.add_comm, min_comm]

theorem put_unique {b d : Bool} {p q : LayerPair}
    (ne : 11 - p.1.card ≠ q.2.card) (h : put b p = put d q) :
    b = d ∧ p = q := by
  have eq (k : Bool) :
      (if k = b then p.1ᶜ else p.2) = (if k = d then q.1ᶜ else q.2) := by
    rw [← read_bit, ← read_bit, h]
  have first := eq b
  rw [ite_eq_left rfl] at first
  have same : b = d := by
    by_contra diff
    rw [ite_eq_right diff] at first
    apply ne
    simpa only [Finset.card_compl, K, Split.Key, Fintype.card_fin]
      using congrArg Finset.card first
  subst d
  rw [ite_eq_left rfl] at first
  have second : p.2 = q.2 := by
    have h' := eq (!b)
    cases b <;> simpa using h'
  refine ⟨rfl, Prod.ext ?_ second⟩
  simpa using congrArg (fun S : Finset K => Sᶜ) first

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
