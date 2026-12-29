module

public import Cyc22LiveMove
public import Cyc22EraseDelete

public section

/- No S30 test expansion. On the actual roster, B is the
   reflection of the complement of the second mask V. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

/-- Negation equivalence relating the reflected zero set and the complementary sites. -/
@[expose] def reflectedComplement (V : Finset G) : ↥(freqZeros V) ≃ ↥(Vᶜ) where
  toFun j := ⟨-j.val,Finset.mem_compl.mpr ((in_freqZeros V j.val).mp j.property)⟩
  invFun i := ⟨-i.val,by
    rw [in_freqZeros,neg_neg]
    exact Finset.mem_compl.mp i.property⟩
  left_inv j := Subtype.ext (neg_neg j.val)
  right_inv i := Subtype.ext (neg_neg i.val)

open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_card

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

attribute [local irreducible] roster

private theorem filter_live (q : ℂ) (k : Finset G × Finset G) (hk : k ∈ roster q) :
    Live q k.1 k.2 := by
  simp only [roster, Finset.mem_filter] at hk
  exact hk.2

theorem roster_live (q : ℂ) (k : ↥(roster q)) : Live q (A q k) k.val.2 := by
  exact filter_live q k.val k.property

theorem actual_masks (q : ℂ) (k : ↥(roster q)) :
    (A q k).card = 11 ∧ (B q k).card = 11 ∧ k.val.2.card = 11 ∧
      (subFourier q (A q k) k.val.2).rank = 10 := by
  have e := roster_live q k
  exact ⟨e.1,reflected_card e.2.1,e.2.1,e.2.2.1⟩

/-- Reflected Fourier transform divided by twenty-two. -/
@[expose] def reflected (q : ℂ) (v : G → ℂ) (i : G) := fwd q v (-i) / 22

theorem reflected_support (q : ℂ) (V : Finset G) (v : G → ℂ)
    (zero : ∀ j ∈ freqZeros V, fwd q v j = 0) :
    ∀ i, i ∉ V → reflected q v i = 0 := by
  intro i hi
  have mem : -i ∈ freqZeros V := by rw [in_freqZeros,neg_neg]; exact hi
  rw [reflected,zero (-i) mem,zero_div]

end Cyc22.LengthInterface.Erasure.Moving
end
