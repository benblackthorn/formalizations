module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorPrice

/-!
# The wire obstruction needed as input to robust pricing

`BlockObstruction` is the upstream interface. For fixed wires and a
fixed positive saving per copy, it rules out having block discounts
for every precision `p` and every positive entropy budget `η`.

Crucially, at each fixed precision and entropy we may choose
a fixed parallelism set `H` and a fixed finite approximation
alphabet of tensors. We must then have expansions for every
block count `k` using these *same* tensors.
-/

public section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- A saving of `δ` per copy, at precision `p` bits and entropy
budget `η` bits, for modular approximation of wires `W`.

A block consists of `H` copies of the wires. `z` is the alphabet
of tensors on this block format, with prices `price`. For each
number `k` of blocks, the approximation is a sum over some words
of length `k`. Each such word must *individually* achieve the
prescribed saving in total explicit price.

Both precision and entropy are per copy (not per block).
-/
structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  /-- Finite nonempty index type of parallel copies of `W` in one block. -/
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  /-- Finite nonempty index type for the alphabet of block tensors `z`. -/
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  /-- Alphabet of complex block tensors on `H → W.Index` indexed by `I`. -/
  z : I → (H → W.Index) → ℂ
  /-- Real price assigned to each block tensor `z i`. -/
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

attribute [instance] BlockDiscount.finH BlockDiscount.nonemptyH
  BlockDiscount.finI BlockDiscount.nonemptyI

/-- For fixed wires and positive saving, block discounts cannot exist
at all precisions and arbitrarily small entropies. -/
class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end OAI.NumberTheory.Transcendence.Tensor
