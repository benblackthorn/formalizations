module

public import ConductorDescent.Applications.BlockBins
import ConductorDescent.Applications.NonzeroProduct
import ConductorDescent.Applications.SlotDivisibility
import Mathlib.Analysis.Complex.Basic

/-!
# At least two distinct block products

A single product of two merged blocks would have all its directed
difference counts divisible by five, which is impossible by binary
indicator nonvanishing.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {r L : ℕ} {z : ℂ}

theorem block_sizes (hn : ∀ x, ‖A x‖ = 1)
    (hs : SplitsIntoCycles r 5 (completedRow A)) (hl : 5 ∣ L)
    (hz : z ≠ 1) {p : ℂ × ℂ} (hm : p ∈ blockBin A L z) :
    BlockSize (physicalBlock A L p.1) ∧ BlockSize (physicalBlock A L p.2) := by
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, he⟩ := mem_blockBin.mp hm
  have hd : p.1 ≠ p.2 := by
    intro h
    apply hz
    rw [← he, h, ← hy, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_pow, hn, one_pow, one_pow, Complex.ofReal_one]
  have h₁ : BlockSize (physicalBlock A L p.1) :=
    label_size hs hl ⟨x.toAdd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      ⟨y, by rw [hy]; exact hd.symm⟩
  have h₂ : BlockSize (physicalBlock A L p.2) :=
    label_size hs hl ⟨y.toAdd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      ⟨x, by rw [hx]; exact hd⟩
  exact ⟨h₁, h₂⟩

private theorem single_block_bin (hn : ∀ x, ‖A x‖ = 1)
    (hs : SplitsIntoCycles r 5 (completedRow A)) (hl : 5 ∣ L)
    (hz : z ≠ 1) (hc : (blockBin A L z).card = 1) :
    ¬ ∀ t : CyclicTime 29, 5 ∣ occurrences (fun x => (A x * star (A (x * t))) ^ L) z := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hm : p ∈ blockBin A L z := by rw [hp]; exact Finset.mem_singleton_self p
  obtain ⟨h₁, h₂⟩ := block_sizes hn hs hl hz hm
  intro h
  apply nonzero_block_product h₁ h₂
  intro d
  obtain ⟨t, rfl⟩ := neg_surjective d
  rw [← singleton_bin hp]
  exact h _

/-- Merge slots with identical labels within each row. Every nonempty
nonidentity bin contains at least two distinct block products, counting
the two rows separately. -/
theorem two_block_products (hp : SplitPair r A B) (hl : 5 ∣ L) (hz : z ≠ 1) :
    let k := (blockBin A L z).card + (blockBin B L z).card
    k = 0 ∨ 2 ≤ k := by
  by_contra! h
  have hd := fun t => physical_bins hp hl t hz
  by_cases ha : (blockBin A L z).card = 1
  · have hb : blockBin B L z = ∅ := Finset.card_eq_zero.mp (by omega)
    exact single_block_bin hp.1 hp.2.2.1 hl hz ha fun t => by
      simpa only [empty_bin hb, add_zero] using hd t
  have he : blockBin A L z = ∅ := Finset.card_eq_zero.mp (by omega)
  exact single_block_bin hp.2.1 hp.2.2.2.1 hl hz (by omega) fun t => by
    simpa only [empty_bin he, zero_add] using hd t

end ConductorDescent
